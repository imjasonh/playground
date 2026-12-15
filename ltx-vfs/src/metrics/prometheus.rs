//! Renders [`EngineMetrics`] in the Prometheus text exposition format,
//! version 0.0.4.

use crate::cache::EngineMetrics;
use crate::ltx::PageKind;
use crate::metrics::page_kind_str;
use crate::metrics::CacheTier;
use crate::metrics::Counter;
use crate::metrics::Gauge;
use crate::metrics::Labels;
use crate::metrics::Latency;
use crate::metrics::StoreOp;
use crate::metrics::LATENCY_BUCKETS_MICROS;
use std::fmt;
use std::fmt::Write;

/// The `Content-Type` of a rendered page.
pub const CONTENT_TYPE: &str = "text/plain; version=0.0.4; charset=utf-8";

/// Label names that the exporter sets itself.
const RESERVED_LABELS: [&str; 4] = ["tier", "page_kind", "op", "le"];

/// A constant label name that Prometheus would reject, that the exporter
/// already uses, or that appears twice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvalidLabelName(pub String);

impl fmt::Display for InvalidLabelName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid Prometheus label name {:?}", self.0)
    }
}

impl std::error::Error for InvalidLabelName {}

/// Renders metrics pages, adding the same constant labels, such as the node
/// and database IDs, to every sample.
#[derive(Debug, Clone, Default)]
pub struct PrometheusExporter {
    const_labels: String,
}

impl PrometheusExporter {
    pub fn new(const_labels: &[(&str, &str)]) -> Result<Self, InvalidLabelName> {
        let mut rendered = String::new();
        for (i, (name, value)) in const_labels.iter().enumerate() {
            let repeated = const_labels[..i].iter().any(|(earlier, _)| earlier == name);
            if !valid_label_name(name) || RESERVED_LABELS.contains(name) || repeated {
                return Err(InvalidLabelName(name.to_string()));
            }
            if !rendered.is_empty() {
                rendered.push(',');
            }
            rendered.push_str(name);
            rendered.push_str("=\"");
            escape_label_value(value, &mut rendered);
            rendered.push('"');
        }
        Ok(Self {
            const_labels: rendered,
        })
    }

    pub fn render(&self, m: &EngineMetrics) -> String {
        let mut out = String::with_capacity(8 * 1024);
        for counter in Counter::ALL {
            let family = format!("{}_total", counter.name());
            header(&mut out, &family, counter.help(), "counter");
            match counter {
                Counter::PageReads => {
                    for kind in [PageKind::Header, PageKind::Interior, PageKind::Leaf] {
                        let labels =
                            format!("tier=\"tier1\",page_kind=\"{}\"", page_kind_str(kind));
                        let value = m.counter(counter, Labels::tier1(kind));
                        self.sample(&mut out, &family, &labels, value);
                    }
                    for tier in [CacheTier::Tier2, CacheTier::Origin] {
                        let labels = format!("tier=\"{}\"", tier.as_str());
                        let value = m.counter(counter, Labels::tier(tier));
                        self.sample(&mut out, &family, &labels, value);
                    }
                }
                Counter::StoreRequests => {
                    for op in StoreOp::ALL {
                        let labels = format!("op=\"{}\"", op.as_str());
                        let value = m.counter(counter, Labels::op(op));
                        self.sample(&mut out, &family, &labels, value);
                    }
                }
                _ => self.sample(&mut out, &family, "", m.counter(counter, Labels::NONE)),
            }
        }
        for gauge in Gauge::ALL {
            header(&mut out, gauge.name(), gauge.help(), "gauge");
            self.sample(&mut out, gauge.name(), "", m.gauge(gauge));
        }
        for latency in Latency::ALL {
            let family = latency.name();
            let h = m.histogram(latency);
            header(&mut out, family, latency.help(), "histogram");
            let bucket = format!("{family}_bucket");
            let mut cumulative = 0;
            for (i, bound) in LATENCY_BUCKETS_MICROS.iter().enumerate() {
                cumulative += h.buckets[i];
                let labels = format!("le=\"{}\"", *bound as f64 / 1e6);
                self.sample(&mut out, &bucket, &labels, cumulative);
            }
            self.sample(&mut out, &bucket, "le=\"+Inf\"", h.count);
            let sum = format!("{}", h.sum_micros as f64 / 1e6);
            self.sample_str(&mut out, &format!("{family}_sum"), "", &sum);
            self.sample(&mut out, &format!("{family}_count"), "", h.count);
        }
        out
    }

    fn sample(&self, out: &mut String, name: &str, labels: &str, value: u64) {
        self.sample_str(out, name, labels, &value.to_string());
    }

    fn sample_str(&self, out: &mut String, name: &str, labels: &str, value: &str) {
        out.push_str(name);
        let sep = if self.const_labels.is_empty() || labels.is_empty() {
            ""
        } else {
            ","
        };
        if !self.const_labels.is_empty() || !labels.is_empty() {
            let _ = write!(out, "{{{}{sep}{labels}}}", self.const_labels);
        }
        out.push(' ');
        out.push_str(value);
        out.push('\n');
    }
}

fn header(out: &mut String, family: &str, help: &str, kind: &str) {
    out.push_str("# HELP ");
    out.push_str(family);
    out.push(' ');
    for c in help.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    let _ = writeln!(out, "\n# TYPE {family} {kind}");
}

fn valid_label_name(name: &str) -> bool {
    let mut chars = name.chars();
    let first_ok = chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
    first_ok && chars.all(|c| c.is_ascii_alphanumeric() || c == '_') && !name.starts_with("__")
}

fn escape_label_value(value: &str, out: &mut String) {
    for c in value.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use std::collections::BTreeSet;

    #[derive(Debug)]
    struct Sample {
        name: String,
        labels: BTreeMap<String, String>,
        value: f64,
    }

    #[derive(Debug, Default)]
    struct Family {
        kind: String,
        samples: Vec<Sample>,
    }

    fn valid_metric_name(name: &str) -> bool {
        let mut chars = name.chars();
        chars
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == ':')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == ':')
    }

    fn parse_labels(s: &str) -> Result<(BTreeMap<String, String>, &str), String> {
        let mut labels = BTreeMap::new();
        let mut rest = s;
        loop {
            if let Some(after) = rest.strip_prefix('}') {
                return Ok((labels, after));
            }
            let eq = rest.find('=').ok_or("label without '='")?;
            let name = &rest[..eq];
            if !valid_label_name(name) {
                return Err(format!("bad label name {name:?}"));
            }
            rest = rest[eq + 1..]
                .strip_prefix('"')
                .ok_or("label value not quoted")?;
            let mut value = String::new();
            let mut chars = rest.char_indices();
            let end = loop {
                match chars.next().ok_or("unterminated label value")? {
                    (i, '"') => break i,
                    (_, '\\') => match chars.next().ok_or("dangling escape")?.1 {
                        '\\' => value.push('\\'),
                        '"' => value.push('"'),
                        'n' => value.push('\n'),
                        c => return Err(format!("bad escape \\{c}")),
                    },
                    (_, '\n') => return Err("raw newline in label value".to_string()),
                    (_, c) => value.push(c),
                }
            };
            if labels.insert(name.to_string(), value).is_some() {
                return Err(format!("duplicate label {name}"));
            }
            rest = &rest[end + 1..];
            if let Some(after) = rest.strip_prefix(',') {
                rest = after;
            } else if !rest.starts_with('}') {
                return Err("expected ',' or '}' after label".to_string());
            }
        }
    }

    /// Parses an exposition page, failing on anything the 0.0.4 text format
    /// doesn't allow, and on families that aren't contiguous.
    fn parse_exposition(text: &str) -> Result<BTreeMap<String, Family>, String> {
        if !text.ends_with('\n') {
            return Err("page must end with a newline".to_string());
        }
        let mut families: BTreeMap<String, Family> = BTreeMap::new();
        let mut helped = BTreeSet::new();
        let mut current: Option<String> = None;
        for (n, line) in text.lines().enumerate() {
            let err = |m: &str| format!("line {}: {m}: {line:?}", n + 1);
            if line.is_empty() {
                return Err(err("empty line"));
            }
            if let Some(rest) = line.strip_prefix("# HELP ") {
                let name = rest.split(' ').next().unwrap_or_default();
                if !valid_metric_name(name) || !helped.insert(name.to_string()) {
                    return Err(err("bad or repeated HELP"));
                }
                continue;
            }
            if let Some(rest) = line.strip_prefix("# TYPE ") {
                let mut parts = rest.split(' ');
                let (Some(name), Some(kind), None) = (parts.next(), parts.next(), parts.next())
                else {
                    return Err(err("TYPE needs a name and a type"));
                };
                if !["counter", "gauge", "histogram", "summary", "untyped"].contains(&kind) {
                    return Err(err("unknown type"));
                }
                if !valid_metric_name(name) || families.contains_key(name) {
                    return Err(err("bad or repeated TYPE"));
                }
                if !helped.contains(name) {
                    return Err(err("TYPE without HELP"));
                }
                families.insert(
                    name.to_string(),
                    Family {
                        kind: kind.to_string(),
                        samples: Vec::new(),
                    },
                );
                current = Some(name.to_string());
                continue;
            }
            if line.starts_with('#') {
                continue;
            }
            let name_end = line.find(['{', ' ']).ok_or_else(|| err("no value"))?;
            let name = &line[..name_end];
            let (labels, rest) = if line[name_end..].starts_with('{') {
                parse_labels(&line[name_end + 1..]).map_err(|e| err(&e))?
            } else {
                (BTreeMap::new(), &line[name_end..])
            };
            let value_str = rest.strip_prefix(' ').ok_or_else(|| err("no space"))?;
            let value: f64 = match value_str {
                "+Inf" => f64::INFINITY,
                "-Inf" => f64::NEG_INFINITY,
                "NaN" => f64::NAN,
                v => v.parse().map_err(|_| err("value is not a float"))?,
            };
            let family_name = current.clone().ok_or_else(|| err("sample before TYPE"))?;
            let family = families.get_mut(&family_name).expect("current family");
            let belongs = match family.kind.as_str() {
                "histogram" => ["_bucket", "_sum", "_count"]
                    .iter()
                    .any(|s| name.strip_suffix(s) == Some(family_name.as_str())),
                _ => name == family_name,
            };
            if !belongs {
                return Err(err("sample outside its family"));
            }
            if family.kind == "counter" && value < 0.0 {
                return Err(err("negative counter"));
            }
            family.samples.push(Sample {
                name: name.to_string(),
                labels,
                value,
            });
        }
        for (name, family) in &families {
            if family.kind != "histogram" {
                continue;
            }
            let mut last = (f64::NEG_INFINITY, 0.0);
            let mut inf = None;
            for s in family
                .samples
                .iter()
                .filter(|s| s.name.ends_with("_bucket"))
            {
                let le = match s.labels.get("le").map(String::as_str) {
                    Some("+Inf") => f64::INFINITY,
                    Some(v) => v.parse().map_err(|_| format!("{name}: bad le"))?,
                    None => return Err(format!("{name}: bucket without le")),
                };
                if le <= last.0 || s.value < last.1 {
                    return Err(format!("{name}: buckets not cumulative"));
                }
                last = (le, s.value);
                if le.is_infinite() {
                    inf = Some(s.value);
                }
            }
            let count = family
                .samples
                .iter()
                .find(|s| s.name.ends_with("_count"))
                .map(|s| s.value);
            if inf.is_none() || inf != count {
                return Err(format!("{name}: +Inf bucket must equal _count"));
            }
        }
        Ok(families)
    }

    fn value(families: &BTreeMap<String, Family>, name: &str, labels: &[(&str, &str)]) -> f64 {
        let family = families
            .iter()
            .find(|(f, _)| name.starts_with(f.as_str()))
            .map(|(_, f)| f)
            .unwrap_or_else(|| panic!("no family for {name}"));
        family
            .samples
            .iter()
            .find(|s| {
                s.name == name
                    && labels
                        .iter()
                        .all(|(k, v)| s.labels.get(*k).map(String::as_str) == Some(*v))
            })
            .unwrap_or_else(|| panic!("no sample {name} {labels:?}"))
            .value
    }

    fn sample_metrics() -> EngineMetrics {
        let mut m = EngineMetrics::default();
        m.add(Counter::PageReads, Labels::tier1(PageKind::Header), 3);
        m.add(Counter::PageReads, Labels::tier(CacheTier::Origin), 2);
        m.add(Counter::XfetchHits, Labels::NONE, 40);
        m.add(Counter::StoreRequests, Labels::op(StoreOp::GetRange), 5);
        m.set(Gauge::L0Segments, 7);
        for micros in [80, 1_200, 30_000, 9_000_000] {
            m.observe(Latency::Commit, micros);
        }
        m
    }

    #[test]
    fn page_is_valid_exposition_format() {
        let exporter = PrometheusExporter::new(&[("node", "n1"), ("db", "orders")]).unwrap();
        let page = exporter.render(&sample_metrics());
        let families = parse_exposition(&page).unwrap_or_else(|e| panic!("{e}\n{page}"));

        assert_eq!(
            families.len(),
            Counter::ALL.len() + Gauge::ALL.len() + Latency::ALL.len()
        );
        for family in families.values() {
            for s in &family.samples {
                assert_eq!(s.labels.get("node").map(String::as_str), Some("n1"));
                assert_eq!(s.labels.get("db").map(String::as_str), Some("orders"));
            }
        }
        let reads = "ltx_vfs_page_reads_total";
        assert_eq!(
            value(
                &families,
                reads,
                &[("tier", "tier1"), ("page_kind", "header")]
            ),
            3.0
        );
        assert_eq!(value(&families, reads, &[("tier", "origin")]), 2.0);
        assert_eq!(value(&families, "ltx_vfs_xfetch_hits_total", &[]), 40.0);
        assert_eq!(
            value(
                &families,
                "ltx_store_requests_total",
                &[("op", "get_range")]
            ),
            5.0
        );
        assert_eq!(value(&families, "ltx_compaction_l0_segments", &[]), 7.0);

        let commit = "ltx_commit_duration_seconds";
        assert_eq!(value(&families, &format!("{commit}_count"), &[]), 4.0);
        assert_eq!(value(&families, &format!("{commit}_sum"), &[]), 9.03128);
        let bucket = format!("{commit}_bucket");
        assert_eq!(value(&families, &bucket, &[("le", "0.0001")]), 1.0);
        assert_eq!(value(&families, &bucket, &[("le", "0.0025")]), 2.0);
        assert_eq!(value(&families, &bucket, &[("le", "2.5")]), 3.0);
        assert_eq!(value(&families, &bucket, &[("le", "+Inf")]), 4.0);
        assert!(page.contains("# TYPE ltx_commit_duration_seconds histogram\n"));
    }

    #[test]
    fn page_without_const_labels_is_valid() {
        let page = PrometheusExporter::default().render(&EngineMetrics::default());
        parse_exposition(&page).unwrap_or_else(|e| panic!("{e}\n{page}"));
        assert!(page.contains("\nltx_gc_sweeps_total 0\n"));
    }

    #[test]
    fn label_values_are_escaped() {
        let exporter = PrometheusExporter::new(&[("branch", "a\"b\\c\nd")]).unwrap();
        let page = exporter.render(&EngineMetrics::default());
        let families = parse_exposition(&page).unwrap_or_else(|e| panic!("{e}\n{page}"));
        let sample = &families["ltx_gc_sweeps_total"].samples[0];
        assert_eq!(sample.labels["branch"], "a\"b\\c\nd");
        assert!(page.contains(r#"branch="a\"b\\c\nd""#));
    }

    #[test]
    fn bad_label_names_are_rejected() {
        for name in ["", "1node", "no-dash", "__reserved", "le", "tier", "op"] {
            assert_eq!(
                PrometheusExporter::new(&[(name, "x")]).unwrap_err(),
                InvalidLabelName(name.to_string())
            );
        }
    }

    #[test]
    fn repeated_label_names_are_rejected() {
        assert_eq!(
            PrometheusExporter::new(&[("node", "a"), ("db", "x"), ("node", "b")]).unwrap_err(),
            InvalidLabelName("node".to_string())
        );
    }

    #[test]
    fn checker_rejects_malformed_pages() {
        for bad in [
            "x 1",
            "# HELP x h\n# TYPE x counter\nx -1\n",
            "# HELP x h\n# TYPE x counter\ny 1\n",
            "# TYPE x counter\nx 1\n",
            "# HELP x h\n# TYPE x counter\nx{a=\"1\",a=\"2\"} 1\n",
            "# HELP x h\n# TYPE x histogram\nx_bucket{le=\"1\"} 2\nx_bucket{le=\"+Inf\"} 1\nx_count 1\n",
        ] {
            assert!(parse_exposition(bad).is_err(), "accepted {bad:?}");
        }
    }
}
