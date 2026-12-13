import Overlap.Sharp
import Overlap.Asymptotics

/-!
# Overlapping local factors on a three-literal SAT template

The main result is `SatRank.main_bound`. Its hypotheses are the group-width
condition and nonzero support agreeing with satisfiability on all signs.
`SatRank.edge_bound` uses the number of unordered pairs explicitly.
-/

open Finset
namespace SatRank
variable {m d T : ℕ} {K : Type*} [Field K]

/-- Public statement with all quantifiers over inputs, the sums of
products, actual clause semantics, and unordered edge counts visible. -/
theorem overlap (hd : 2 ≤ d) (t : Fin T → Term m d K)
    (correct : ∀ z : (Fin m × Fin d) → Bool,
      (∑ j, ∏ k, (t j).factor k (fun p => z p.val)) ≠ 0 ↔
        ∃ v : CNF.Var m d → Bool, ∀ s, CNF.Holds v (CNF.clause z s)) :
    (2 : ℝ)^m ≤ ∑ j, (1 + (2 * ((t j).edgeCount : ℝ) /
      ((m : ℝ) * d)) / ((d : ℝ)-1))^m :=
  edge_bound hd t correct

/-- The lower bound in the README's nine-switch example. -/
theorem nine_switches (t : Fin T → Term 3 3 K) (ok : Represents t)
    (sparse : ∀ j, (t j).avgDegree ≤ 1) : 3 ≤ T := by
  have h := many_terms (by decide : 2 ≤ 3) t ok (by norm_num; exact sparse)
  by_contra! hn
  have hu : (T : ℝ) ≤ 2 := by exact_mod_cast (show T ≤ 2 by omega)
  norm_num at h
  linarith
end SatRank
