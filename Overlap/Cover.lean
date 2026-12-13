import Overlap.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum

/-! A bipartite cover and an injective partial matching, from Hall's theorem.
The proof adds dummy columns. It needs no graph-algorithm oracle. -/
open Finset
open scoped Classical
noncomputable section
namespace SatRank
variable {m d : ℕ} {K : Type*}

/-- Cover every edge with row set R and column set C. At least as many
distinct rows can be matched to distinct actual columns. -/
theorem cover_matching (N : Fin m → Finset (Fin m)) :
    ∃ (R C L : Finset (Fin m)) (f : Fin m → Fin m),
      (∀ i j, j ∈ N i → i ∈ R ∨ j ∈ C) ∧
      R.card + C.card ≤ L.card ∧ Set.InjOn f L ∧ ∀ i ∈ L, f i ∈ N i := by
  classical
  let cost (S : Finset (Fin m)) := Sᶜ.card + (S.biUnion N).card
  obtain ⟨S, -, hmin⟩ := exists_min_image univ cost univ_nonempty
  have h0 : cost S ≤ m := by simpa [cost] using hmin ∅ (mem_univ _)
  let k := m - cost S
  let A (i : Fin m) := (N i).disjSum (univ : Finset (Fin k))
  have hHall : ∀ W : Finset (Fin m), W.card ≤ (W.biUnion A).card := by
    intro W
    rcases W.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp
    have hsub : (W.biUnion N).disjSum (univ : Finset (Fin k)) ⊆ W.biUnion A := by
      intro x hx
      rcases x with i | j
      · obtain ⟨u, hu, hi⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hx)
        exact mem_biUnion.mpr ⟨u, hu, inl_mem_disjSum.mpr hi⟩
      · exact mem_biUnion.mpr ⟨w, hw, inr_mem_disjSum.mpr (mem_univ _)⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [card_disjSum, card_univ, Fintype.card_fin]
    have h := hmin W (mem_univ _)
    have hc := card_add_card_compl W
    rw [Fintype.card_fin] at hc
    change cost S ≤ Wᶜ.card + (W.biUnion N).card at h
    unfold k
    omega
  obtain ⟨g, hg, hA⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hHall
  let f (i : Fin m) := (g i).elim id (fun _ => i)
  let L := univ.filter fun i => g i = Sum.inl (f i)
  have hL (i) (hi : i ∈ L) : g i = Sum.inl (f i) := (mem_filter.mp hi).2
  have hsmall : Lᶜ.card ≤ k := by
    have sub : Lᶜ.image g ⊆ (∅ : Finset (Fin m)).disjSum (univ : Finset (Fin k)) := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      cases hgi : g i with
      | inl j =>
        exfalso
        exact mem_compl.mp hi (by simp [L, f, hgi])
      | inr j => exact inr_mem_disjSum.mpr (mem_univ _)
    simpa only [card_image_of_injective _ hg, card_disjSum, card_empty, zero_add,
      card_univ, Fintype.card_fin] using card_le_card sub
  refine ⟨Sᶜ, S.biUnion N, L, f, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i ∈ S
    · exact Or.inr (mem_biUnion.mpr ⟨i, hi, hij⟩)
    · exact Or.inl (mem_compl.mpr hi)
  · have hc := card_add_card_compl L
    rw [Fintype.card_fin] at hc
    change cost S ≤ L.card
    unfold k at hsmall
    omega
  · intro i hi j hj h
    apply hg
    rw [hL i hi, hL j hj, h]
  · intro i hi
    have ha := hA i
    rw [hL i hi] at ha
    exact inl_mem_disjSum.mp ha

namespace Term
/-- Each subset of the matched rows specifies at least one compatible choice.
The empty matching contributes too. -/
theorem subsets_le (t : Term m d K) (s : Draw m d) (L : Finset (Fin m))
    (f : Fin m → Fin m) (hf : Set.InjOn f L)
    (he : ∀ i ∈ L, f i ∈ t.nbr s i) :
    2 ^ L.card ≤ t.matchCount s := by
  classical
  calc
    _ = ∑ _U ∈ L.powerset, (1 : ℕ) := by simp
    _ ≤ ∑ U ∈ L.powerset, t.ways s U := by
      refine sum_le_sum ?_
      intro U hu
      have hU := mem_powerset.mp hu
      let e : t.Pick U := fun i =>
        ⟨((s i.val).val.1, right s (f i.val)), (mem_filter.mp (he i.val (hU i.property))).2⟩
      have ok : t.Fits s e := by
        constructor
        · intro i j hij
          exact Subtype.ext (hf (hU i.property) (hU j.property) hij)
        · intro i
          exact ⟨rfl, rfl⟩
      exact Nat.succ_le_of_lt (card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ok⟩⟩)
    _ ≤ t.matchCount s := sum_le_sum_of_subset (subset_univ _)
end Term
end SatRank
