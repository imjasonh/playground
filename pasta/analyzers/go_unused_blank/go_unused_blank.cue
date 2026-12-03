// go_unused_blank flags `_ = x` — assigning a bare identifier to the
// blank identifier. Go's compiler already rejects unused local
// variables, so `_ = x` is the standard way dead or unused variables
// survive compilation (for example `x++; _ = x` or silencing a
// leftover variable after a refactor).
//
// Legitimate blank assignments have a non-identifier RHS (such as
// `_ = f.Close()` to ignore a return value) or use a `var _ T = ...`
// declaration (such as an interface check), neither of which matches
// this rule.

package go_unused_blank

import (
	"github.com/imjasonh/pasta/schema"
	golang "github.com/imjasonh/pasta/lang/go"
)

go_unused_blank: schema.#Analyzer & {
	name:    "go_unused_blank"
	version: "0.1.0"
	doc:     "Flag `_ = x` blank assignments to bare identifiers (dead or unused variables)"
	facts: {}

	rules: blank_ident: {
		name: "blank_ident"
		doc:  "Assigning a bare identifier to `_` usually hides a dead or unused variable"
		languages: [golang.Name]
		requires: []
		provides: []

		match: {
			node: "assignment_statement"
			fields: {
				left: {
					capture: "lhs_list"
					pattern: {node: "expression_list"}
				}
				operator: {capture: "op"}
				right: {
					capture: "rhs_list"
					pattern: {node: "expression_list"}
				}
			}
			where: [
				{op: "token_eq", args: ["@op", "="]},
				{op: "matches", args: ["@lhs_list", "^_(\\s*,\\s*_)*$"]},
				{op: "not_matches", args: ["@rhs_list", "^_(\\s*,\\s*_)*$"]},
			]
		}

		pre_conditions: [
			{
				check: "all_children_type"
				args: {cap: "@lhs_list", type: "identifier"}
			},
			{
				check: "all_children_type"
				args: {cap: "@rhs_list", type: "identifier"}
			},
		]

		diagnose: {
			message:  "blank assignment `@lhs_list = @rhs_list` usually hides an unused or dead variable; remove the variable or use it"
			severity: "warning"
		}
	}
}
