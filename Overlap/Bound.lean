import Overlap.Rank
import Overlap.Counting
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum over all ordered draws, then normalize and apply AM-GM. -/
open Finset
open scoped Classical
noncomputable section
namespace SatRank
variable {m d T : ℕ} {K : Type*} [Field K]

/-- A denominator-free bound retaining the per-group degree sums. -/
theorem integral_bound (terms : Fin T → Term m d K)
    (ok : ∀ z, (∑ j, (terms j).value z) ≠ 0 ↔ AtMostOne z) :
    (d * (d - 1)) ^ m * 2^m ≤ ∑ j, ∏ i, ((terms j).q i + d * (d - 1)) := by
  calc
    _ = ∑ _s : Draw m d, 2^m := by
      rw [sum_const, card_univ, Fintype.card_fun, card_pair, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ s : Draw m d, ∑ j, (terms j).matchCount s :=
      sum_le_sum fun s _ => draw_bound terms ok s
    _ = ∑ j, ∑ s : Draw m d, (terms j).matchCount s := sum_comm
    _ ≤ _ := sum_le_sum fun j _ => (terms j).total_matches

namespace Term
variable {F : Type*}

/-- Average number of distinct neighbours per input position.
The numerator counts both orientations, once each. -/
def avgDegree (t : Term m d F) : ℝ :=
  (∑ i, (t.q i : ℝ)) / ((m : ℝ) * d)

theorem avgDegree_nonneg (t : Term m d F) : 0 ≤ t.avgDegree := by
  unfold avgDegree
  positivity

private theorem amgm (hm : m ≠ 0) (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ ((∑ i, x i) / (m : ℝ)) ^ m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin m => 1) x
    (fun _ _ => zero_le_one) (by simpa using hm') (fun i _ => hx i)
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at h
  have hp : 0 ≤ ∏ i, x i := prod_nonneg fun i _ => hx i
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h m
  rwa [Real.rpow_inv_natCast_pow hp hm] at hpow

theorem term_bound (hd : 2 ≤ d) (t : Term m d F) :
    (∏ i, ((t.q i : ℝ) + d * ((d : ℝ)-1))) ≤
    ((d : ℝ) * (d-1))^m * (1 + t.avgDegree / (d-1))^m := by
  by_cases hm : m = 0
  · subst m
    simp
  have hd' : 0 < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < d from hd))
  have hd₀ : (d : ℝ) ≠ 0 := by linarith
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  apply (amgm hm (fun i => (t.q i : ℝ) + d*((d : ℝ)-1)) (fun _ => by positivity)).trans
  rw [← mul_pow]
  apply le_of_eq
  congr 1
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold avgDegree
  field_simp
  ring
end Term

/-- The bound for arbitrary sums of products representing at-most-one per group
by nonvanishing alone. -/
theorem overlap_bound (hd : 2 ≤ d) (terms : Fin T → Term m d K)
    (ok : ∀ z, (∑ j, (terms j).value z) ≠ 0 ↔ AtMostOne z) :
    (2 : ℝ)^m ≤ ∑ j, (1 + (terms j).avgDegree / (d-1))^m := by
  have hd' : 0 < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < d from hd))
  have h₁ : 1 ≤ d := by omega
  have h := Nat.cast_le (α := ℝ) |>.mpr (integral_bound terms ok)
  push_cast [Nat.cast_sub h₁] at h
  apply le_of_mul_le_mul_left _ (show 0 < ((d : ℝ) * (d-1))^m by positivity)
  rw [mul_sum]
  exact h.trans (sum_le_sum fun j _ => (terms j).term_bound hd)
end SatRank
