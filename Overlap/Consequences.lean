import Overlap.Degree
import Overlap.Template
import Mathlib.Tactic.NormNum

/-! Equation (1) for the concrete three-literal template, and consequences. -/
open Finset
open scoped Classical
noncomputable section
namespace SatRank
variable {m d T : ℕ} {K : Type*} [Field K]

/-- The certificate must work on every sign string; the nonzero values
are arbitrary, and no condition of disjointness is placed on the scopes. -/
def Represents (terms : Fin T → Term m d K) : Prop :=
  ∀ z : Input m d, (∑ j, (terms j).value z) ≠ 0 ↔ CNF.Satisfiable z

/-- Equation (1) of overlap.md. See Term.degree_eq for the edge-count version. -/
theorem main_bound (hd : 2 ≤ d) (terms : Fin T → Term m d K) (ok : Represents terms) :
    (2 : ℝ)^m ≤ ∑ j, (1 + (terms j).avgDegree / ((d : ℝ)-1))^m :=
  overlap_bound hd terms (fun z => (ok z).trans (CNF.satisfiable_iff z))

theorem edge_bound (hd : 2 ≤ d) (terms : Fin T → Term m d K) (ok : Represents terms) :
    (2 : ℝ)^m ≤ ∑ j, (1 + (2 * ((terms j).edgeCount : ℝ) /
        ((m : ℝ) * d)) / ((d : ℝ) - 1)) ^ m := by
  simpa only [Term.degree_eq] using main_bound hd terms ok

theorem many_terms (hd : 2 ≤ d) (terms : Fin T → Term m d K) (ok : Represents terms)
    (h : ∀ j, (terms j).avgDegree ≤ ((d : ℝ)-1)/2) :
    (4/3 : ℝ)^m ≤ (T : ℝ) := by
  have hp : 0 < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < d from hd))
  have hb : (2 : ℝ)^m ≤ (T : ℝ) * (3/2 : ℝ)^m := by
    apply (main_bound hd terms ok).trans
    calc
      _ ≤ ∑ _j : Fin T, (3/2 : ℝ)^m := by
        apply sum_le_sum
        intro j _
        have hq := (div_le_iff₀ hp).mpr (show (terms j).avgDegree ≤ (1/2)*((d : ℝ)-1) by
          linarith [h j])
        have hn := (terms j).avgDegree_nonneg
        exact pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (4/3 : ℝ) = 2/(3/2) by norm_num, div_pow]
  exact (div_le_iff₀ (by positivity)).mpr hb

/-- An actual term of large average degree, expressed with a real m-th root. -/
theorem some_dense (hm : 0 < m) (hd : 2 ≤ d) (terms : Fin T → Term m d K)
    (ok : Represents terms) :
    ∃ j, ((d : ℝ)-1) * (2 * (T : ℝ) ^ (-(m : ℝ)⁻¹) - 1) ≤ (terms j).avgDegree := by
  have hb := main_bound hd terms ok
  have ht : T ≠ 0 := by
    intro hz
    subst T
    simp at hb
    exact (not_le_of_gt (by positivity : (0:ℝ) < 2^m)) hb
  have ht' : 0 < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
  have hp : 0 < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < d from hd))
  letI : NeZero T := ⟨ht⟩
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => (terms i).avgDegree) univ_nonempty
  let x := 1 + (terms j).avgDegree / ((d : ℝ)-1)
  have hx : 0 ≤ x := by
    have := (terms j).avgDegree_nonneg
    unfold x
    positivity
  have hub : (2 : ℝ)^m ≤ (T : ℝ) * x^m := by
    apply hb.trans
    calc
      _ ≤ ∑ _i : Fin T, x^m := by
        apply sum_le_sum
        intro i hi
        have := (terms i).avgDegree_nonneg
        exact pow_le_pow_left₀ (by positivity)
          (by unfold x; exact add_le_add_left (div_le_div_of_nonneg_right (hj i hi) hp.le) _) m
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hroot : 2 * (T : ℝ) ^ (-(m : ℝ)⁻¹) ≤ x := by
    apply le_of_pow_le_pow_left₀ hm.ne' hx
    rw [Real.rpow_neg ht'.le, mul_pow, inv_pow, Real.rpow_inv_natCast_pow ht'.le hm.ne',
      ← div_eq_mul_inv, div_le_iff₀ ht', mul_comm]
    exact hub
  refine ⟨j, ?_⟩
  unfold x at hroot
  rw [mul_comm, ← le_div_iff₀ hp]
  linarith

/-- The read-occurrence bound, for the expanded expression only. -/
theorem some_many_reads {s : ℕ} (hm : 0 < m) (hd : 2 ≤ d) (hs : 2 ≤ s)
    (terms : Fin T → Term m d K) (ok : Represents terms)
    (width : ∀ j k, ((terms j).scope k).card ≤ s) :
    ∃ j, ((m : ℝ)*d*(d-1)/(s-1)) * (2 * (T : ℝ) ^ (-(m : ℝ)⁻¹) - 1) ≤
      ((terms j).reads : ℝ) := by
  obtain ⟨j,hj⟩ := some_dense hm hd terms ok
  have hN : 0 < (m : ℝ)*d := by positivity
  have hp : 0 < (s : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < s from hs))
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((terms j).pair_budget (width j))
  push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at hh
  unfold Term.avgDegree at hj
  have hprod := ((le_div_iff₀ hN).mp hj).trans hh
  refine ⟨j, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  convert hprod using 1 <;> ring
end SatRank
