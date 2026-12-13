import Overlap.Bound

/-! Relate the per-group count to 2 |E| / (md), without multiplicities. -/
open Finset
open scoped Classical
noncomputable section
namespace SatRank.Term
variable {m d : ℕ} {K : Type*}

theorem edge_symm (t : Term m d K) {u v : Pos m d} (h : t.edge u v) : t.edge v u := by
  obtain ⟨hn,k,h₁,h₂⟩ := h
  exact ⟨hn.symm,k,h₂,h₁⟩

def directed (t : Term m d K) : Finset (Pos m d × Pos m d) :=
  univ.filter fun e => t.edge e.1 e.2

@[simp] theorem mem_directed (t : Term m d K) (e : Pos m d × Pos m d) :
    e ∈ t.directed ↔ t.edge e.1 e.2 := by simp [directed]

private def pairEquiv (t : Term m d K) : (Σ i, t.Out i) ≃ ↥t.directed where
  toFun x := ⟨((x.1,x.2.val.1), x.2.val.2), (mem_directed _ _).mpr x.2.property⟩
  invFun y := ⟨y.val.1.1, (y.val.1.2, y.val.2), (mem_directed _ _).mp y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem directed_card (t : Term m d K) : t.directed.card = ∑ i, t.q i := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (pairEquiv t), Fintype.card_sigma]
  rfl

/-- Fix any numbering of the inputs and count each edge in increasing order. -/
def edgeCount (t : Term m d K) : ℕ :=
  let idx := Fintype.equivFin (Pos m d)
  (t.directed.filter (fun p => idx p.1 < idx p.2)).card

theorem handshaking (t : Term m d K) : (∑ i, t.q i) = 2*t.edgeCount := by
  classical
  let idx := Fintype.equivFin (Pos m d)
  let P (p : Pos m d × Pos m d) := idx p.1 < idx p.2
  have hs : (t.directed.filter P).card = (t.directed.filter (fun p => ¬ P p)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨he,hl⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_directed _ _).mpr (t.edge_symm ((mem_directed _ _).mp he)),
        not_lt_of_ge (le_of_lt hl)⟩
    · intro p hp
      obtain ⟨he,hl⟩ := mem_filter.mp hp
      have hedge := (mem_directed _ _).mp he
      exact mem_filter.mpr ⟨(mem_directed _ _).mpr (t.edge_symm hedge),
        lt_of_le_of_ne (le_of_not_gt hl) (fun h => hedge.1 (idx.injective h.symm))⟩
    · intros; rfl
    · intros; rfl
  rw [← directed_card, ← filter_card_add_filter_neg_card_eq_card P, ← hs, two_mul]
  rfl

theorem degree_eq (t : Term m d K) :
    t.avgDegree = (2 * (t.edgeCount : ℝ)) / ((m : ℝ)*d) := by
  unfold avgDegree
  rw [← Nat.cast_sum, handshaking, Nat.cast_mul, Nat.cast_ofNat]

def reads (t : Term m d K) : ℕ := ∑ k, (t.scope k).card

theorem pair_budget (t : Term m d K) {s : ℕ} (hs : ∀ k, (t.scope k).card ≤ s) :
    (∑ i, t.q i) ≤ (s-1) * t.reads := by
  have hsub : t.directed ⊆ univ.biUnion (fun k => (t.scope k).offDiag) := by
    intro p hp
    obtain ⟨hne,k,hu,hv⟩ := (mem_directed _ _).mp hp
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_offDiag.mpr ⟨hu,hv,hne⟩⟩
  rw [← directed_card, reads, Finset.mul_sum]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro k _
  rw [offDiag_card]
  calc
    _ = ((t.scope k).card - 1) * (t.scope k).card := by rw [Nat.sub_mul, one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hs k) 1)
end SatRank.Term
