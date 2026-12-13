import Overlap.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image

/-! Count all draws admitting a prescribed matching. Everything here is an
inequality of natural numbers. No independence between terms is assumed. -/
open Finset
open scoped Classical
noncomputable section
namespace SatRank
variable {m d : ℕ}

private def cell (p : Pair d) (a b : Prop) [Decidable a] [Decidable b] : Finset (Pair d) :=
  univ.filter fun u => (a → u.val.1 = p.val.1) ∧ (b → u.val.2 = p.val.2)

/-- We charge at most d possibilities when only the first coordinate is
fixed, and d - 1 when only the second is fixed. There are equally many
fixed first and fixed second coordinates over all groups. -/
private theorem cell_bound (p : Pair d) (a b : Prop) [Decidable a] [Decidable b] :
    (cell p a b).card ≤
      (if ¬a then d - 1 else 1) * (if ¬b then d else 1) := by
  classical
  by_cases ha : a <;> by_cases hb : b
  · have sub : cell p a b ⊆ {p} := by
      intro u hu
      obtain ⟨h, k⟩ := (mem_filter.mp hu).2
      exact mem_singleton.mpr (Subtype.ext (Prod.ext (h ha) (k hb)))
    simpa [ha, hb] using card_le_card sub
  · have h : (cell p a b).card ≤ (univ : Finset (Fin d)).card := by
      apply card_le_card_of_injOn (fun u => u.val.2) (fun u _ => mem_univ _)
      intro u hu v hv he
      exact Subtype.ext (Prod.ext (((mem_filter.mp hu).2.1 ha).trans
        ((mem_filter.mp hv).2.1 ha).symm) he)
    simpa [ha, hb] using h
  · have h : (cell p a b).card ≤ (univ.erase p.val.2).card := by
      apply card_le_card_of_injOn (fun u => u.val.1)
      · intro u hu
        exact mem_erase.mpr ⟨fun he => pair_ne u
          (he.trans ((mem_filter.mp hu).2.2 hb).symm), mem_univ _⟩
      · intro u hu v hv he
        exact Subtype.ext (Prod.ext he (((mem_filter.mp hu).2.2 hb).trans
          ((mem_filter.mp hv).2.2 hb).symm))
    simpa [ha, hb, card_erase_of_mem] using h
  · have hu : cell p a b = univ := by ext; simp [cell, ha, hb]
    rw [hu, card_univ, card_pair, if_pos ha, if_pos hb, mul_comm]

private theorem free_slots (U : Finset (Fin m)) (n : ℕ) :
    (∏ i, if i ∉ U then n else 1) = n ^ Uᶜ.card := by
  classical
  calc
    _ = ∏ i, if i ∈ Uᶜ then n else 1 := by simp only [mem_compl]
    _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]

namespace Term
variable {K : Type*}

theorem fits_count (t : Term m d K) (U : Finset (Fin m)) (e : t.Pick U) :
    (univ.filter fun s : Draw m d => t.Fits s e).card ≤ (d * (d-1)) ^ Uᶜ.card := by
  classical
  by_cases h : ∃ s, t.Fits s e
  · obtain ⟨s₀, inj, h₀⟩ := h
    let V : Finset (Fin m) := univ.image (fun i => (e i).val.2.1)
    have hv : V.card = U.card := by
      unfold V
      rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]
    let cells (i : Fin m) := cell (s₀ i) (i ∈ U) (i ∈ V)
    have hsub : (univ.filter fun s : Draw m d => t.Fits s e) ⊆ Fintype.piFinset cells := by
      intro s hs
      have he := (mem_filter.mp hs).2.2
      refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro hi
        exact (he ⟨i, hi⟩).1.trans (h₀ ⟨i, hi⟩).1.symm
      · intro hi
        obtain ⟨j, -, rfl⟩ := mem_image.mp hi
        exact (he j).2.trans (h₀ j).2.symm
    apply le_trans (card_le_card hsub)
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ i, (if i ∉ U then d-1 else 1) * (if i ∉ V then d else 1) := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i _
        exact cell_bound (s₀ i) (i ∈ U) (i ∈ V)
      _ = _ := by
        rw [prod_mul_distrib, free_slots, free_slots, card_compl, card_compl,
          hv, ← mul_pow, mul_comm (d-1) d]
  · push Not at h
    simp [h]

theorem ways_total (t : Term m d K) (U : Finset (Fin m)) :
    (∑ s : Draw m d, t.ways s U) ≤ (∏ i ∈ U, t.q i) * (d*(d-1)) ^ Uᶜ.card := by
  classical
  have hp : Fintype.card (t.Pick U) = ∏ i ∈ U, t.q i := by
    unfold Pick
    rw [Fintype.card_pi, ← prod_attach U t.q]
    rfl
  unfold ways
  simp only [Finset.card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e : t.Pick U, (d*(d-1)) ^ Uᶜ.card := by
      refine sum_le_sum fun e _ => ?_
      simpa only [Finset.card_filter] using t.fits_count U e
    _ = _ := by rw [sum_const, card_univ, hp, nsmul_eq_mul, Nat.cast_id]

/-- The integral, unnormalized form of the average matching estimate. -/
theorem total_matches (t : Term m d K) :
    (∑ s : Draw m d, t.matchCount s) ≤ ∏ i, (t.q i + d*(d-1)) := by
  unfold matchCount
  rw [sum_comm, Fintype.prod_add t.q (fun _ => d*(d-1))]
  refine sum_le_sum fun U _ => ?_
  rw [prod_const]
  exact t.ways_total U

end Term
end SatRank
