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
					pattern: {
						node: "expression_list"
						children: [{capture: "lhs", pattern: {node: "identifier"}}]
					}
				}
				operator: {capture: "op"}
				right: {
					capture: "rhs_list"
					pattern: {
						node: "expression_list"
						children: [{capture: "rhs", pattern: {node: "identifier"}}]
					}
				}
			}
			where: [
				{op: "token_eq", args: ["@op", "="]},
				{op: "eq", args: ["@lhs", "_"]},
				{op: "neq", args: ["@rhs", "_"]},
				{op: "named_child_count", args: ["@lhs_list", "1"]},
				{op: "named_child_count", args: ["@rhs_list", "1"]},
			]
		}

		diagnose: {
			message:  "blank assignment `_ = @rhs` usually hides an unused or dead variable; remove the variable or use it"
			severity: "warning"
		}
	}
}
