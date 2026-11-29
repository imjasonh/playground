# Email alerting when stream-boids stops streaming unexpectedly.
#
# stream-boids writes a 1/0 gauge (custom.googleapis.com/stream_boids/streaming)
# once a minute: 1 while ffmpeg is encoding and (when YouTube API polling is
# enabled) the broadcast is live; 0 otherwise.
#
# The alert policy is created only when var.alert_email is set (via the
# GCP_ALERT_EMAIL GitHub environment secret or TF_VAR_alert_email), and is
# enabled only while var.running is true so intentional stops never page.

resource "google_monitoring_metric_descriptor" "streaming" {
  count = var.alert_email != "" ? 1 : 0

  type         = "custom.googleapis.com/stream_boids/streaming"
  display_name = "stream-boids streaming heartbeat"
  description  = "1 while stream-boids is actively encoding and live, 0 otherwise."
  metric_kind  = "GAUGE"
  value_type   = "INT64"

  depends_on = [google_project_service.services]
}

resource "google_monitoring_notification_channel" "email" {
  count = var.alert_email != "" ? 1 : 0

  display_name = "${var.name} alerts"
  type         = "email"
  labels = {
    email_address = var.alert_email
  }

  depends_on = [google_project_service.services]
}

resource "google_monitoring_alert_policy" "stream_down" {
  count = var.alert_email != "" ? 1 : 0

  display_name = "${var.name} stream stopped unexpectedly"
  combiner     = "OR"
  enabled      = var.running

  conditions {
    display_name = "No streaming heartbeat for 5 minutes"
    condition_absent {
      filter   = "metric.type=\"custom.googleapis.com/stream_boids/streaming\" AND resource.type=\"global\""
      duration = "300s"
      aggregations {
        alignment_period   = "60s"
        per_series_aligner = "ALIGN_MEAN"
      }
      trigger {
        count = 1
      }
    }
  }

  conditions {
    display_name = "Stream not live for 3 minutes"
    condition_threshold {
      filter          = "metric.type=\"custom.googleapis.com/stream_boids/streaming\" AND resource.type=\"global\""
      comparison      = "COMPARISON_LT"
      threshold_value = 1
      duration        = "180s"
      aggregations {
        alignment_period   = "60s"
        per_series_aligner = "ALIGN_MIN"
      }
      trigger {
        count = 1
      }
    }
  }

  notification_channels = [google_monitoring_notification_channel.email[0].id]

  alert_strategy {
    auto_close = "1800s"
  }

  documentation {
    mime_type = "text/markdown"
    content   = "The `stream-boids` stream stopped unexpectedly (either the VM/container stopped sending heartbeats, ffmpeg failed to stay connected, or the YouTube broadcast went offline).\n\nLogs: https://console.cloud.google.com/logs/query;query=resource.type%3D%22gce_instance%22%20logName%3D%22projects%2F${var.project_id}%2Flogs%2Fcos_containers%22?project=${var.project_id}"
  }

  depends_on = [
    google_monitoring_metric_descriptor.streaming,
    google_monitoring_notification_channel.email,
  ]
}
