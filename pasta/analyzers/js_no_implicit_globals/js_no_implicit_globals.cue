// js_no_implicit_globals flags top-level assignment to an identifier.
// ESLint `no-implicit-globals` covers the same ground.

package js_no_implicit_globals

import (
	"github.com/imjasonh/pasta/schema"
	jslang "github.com/imjasonh/pasta/lang/javascript"
	tslang "github.com/imjasonh/pasta/lang/typescript"
	tsxlang "github.com/imjasonh/pasta/lang/tsx"
)

_langs: [jslang.Name, tslang.Name, tsxlang.Name]

_base: {
	languages: _langs
}

js_no_implicit_globals: schema.#Analyzer & {
	name:    "js_no_implicit_globals"
	version: "0.1.0"
	doc:     "top-level assignment to an identifier"
	facts: {
		declared: {kind: "declared"}
	}
	rules: {
		collect_declared: _base & {
			name:     "collect_declared"
			doc:      "Record identifiers declared at module scope"
			requires: []
			provides: ["declared"]
			match: {
				node: "variable_declarator"
				fields: {
					name: {capture: "decl", pattern: {node: "identifier"}}
				}
			}
			emit: [{fact: "declared", attach: "decl"}]
		}
		js_no_implicit_globals: _base & {
			name:     "js_no_implicit_globals"
			doc:      "top-level assignment to an undeclared identifier"
			requires: ["declared"]
			provides: []
			match: {
				node: "program"
				adjacent: [{
					node: "expression_statement"
					children: [{
						node: "assignment_expression"
						fields: {
							left: {capture: "lhs", pattern: {node: "identifier"}}
						}
					}]
				}]
				where: [{op: "not_has_fact", args: ["@lhs", "declared"]}]
			}
			diagnose: {
				severity: "warning"
				message:  "top-level assignment to an identifier"
			}
		}
	}
}
