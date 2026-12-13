import Overlap.Consequences

/-! The single product over all within-group pairs attains degree d-1. -/
open Finset
open scoped Classical
noncomputable section
namespace SatRank
variable {m d : ℕ} {K : Type*} [Field K]

theorem one_term_lower (hm : 0 < m) (hd : 2 ≤ d) (t : Term m d K)
    (ok : Represents (fun _ : Fin 1 => t)) : (d : ℝ)-1 ≤ t.avgDegree := by
  obtain ⟨j,h⟩ := some_dense hm hd _ ok
  simp at h
  linarith

namespace Example
abbrev Indices (m d : ℕ) := Fin m × {p : Fin d × Fin d // p.1 < p.2}
abbrev Index (m d : ℕ) := Fin (Fintype.card (Indices m d))

def pos₁ (k : Index m d) : Pos m d :=
  let p := (Fintype.equivFin (Indices m d)).symm k
  (p.1, p.2.val.1)
def pos₂ (k : Index m d) : Pos m d :=
  let p := (Fintype.equivFin (Indices m d)).symm k
  (p.1, p.2.val.2)

theorem list_pair (i : Fin m) (a b : Fin d) (h : a < b) :
    ∃ k : Index m d, pos₁ k = (i,a) ∧ pos₂ k = (i,b) := by
  refine ⟨Fintype.equivFin (Indices m d) (i, ⟨(a,b),h⟩), ?_⟩
  simp [pos₁, pos₂]

def pairTerm (K : Type*) [Field K] (m d : ℕ) : Term m d K where
  arity := Fintype.card (Indices m d)
  scope k := {pos₁ (m := m) (d := d) k, pos₂ (m := m) (d := d) k}
  factor k u :=
    if u ⟨pos₁ (m := m) (d := d) k, by simp⟩ = true ∧
       u ⟨pos₂ (m := m) (d := d) k, by simp⟩ = true then 0 else 1

theorem pair_ok : Represents (fun _ : Fin 1 => pairTerm K m d) := by
  intro z
  rw [CNF.satisfiable_iff, Fin.sum_univ_one]
  change (∏ k : Index m d, (if z (pos₁ k) = true ∧ z (pos₂ k) = true then (0 : K) else 1)) ≠ 0 ↔ _
  rw [prod_ne_zero_iff]
  constructor
  · intro h i a b ha hb
    have excl (x y : Fin d) (hx : z (i,x) = true) (hy : z (i,y) = true) : ¬ x < y := by
      intro hxy
      obtain ⟨k,hk,hl⟩ := list_pair i x y hxy
      apply h k (mem_univ _)
      exact if_pos ⟨hk.symm ▸ hx, hl.symm ▸ hy⟩
    exact le_antisymm (le_of_not_gt (excl b a hb ha)) (le_of_not_gt (excl a b ha hb))
  · intro h k _
    have hn : ¬(z (pos₁ k) = true ∧ z (pos₂ k) = true) := by
      rintro ⟨ha,hb⟩
      let p := (Fintype.equivFin (Indices m d)).symm k
      exact (ne_of_lt p.2.property) (h p.1 p.2.val.1 p.2.val.2 ha hb)
    rw [if_neg hn]
    exact one_ne_zero

theorem pair_edge {a b : Pos m d} :
    (pairTerm K m d).edge a b ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  constructor
  · rintro ⟨hne,k,ha,hb⟩
    have he : a.1 = b.1 := by
      change a ∈ ({pos₁ k, pos₂ k} : Finset (Pos m d)) at ha
      change b ∈ ({pos₁ k, pos₂ k} : Finset (Pos m d)) at hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rfl
    exact ⟨he, fun h => hne (Prod.ext he h)⟩
  · rcases a with ⟨i,x⟩
    rcases b with ⟨j,y⟩
    rintro ⟨(h : i=j),(hn : x ≠ y)⟩
    subst j
    refine ⟨fun he => hn (Prod.mk.inj he).2, ?_⟩
    rcases lt_or_gt_of_ne hn with hxy | hyx
    · obtain ⟨k,hk,hl⟩ := list_pair i x y hxy
      refine ⟨k, ?_⟩
      simp [pairTerm,hk,hl]
    · obtain ⟨k,hk,hl⟩ := list_pair i y x hyx
      refine ⟨k, ?_⟩
      simp [pairTerm,hk,hl]

private def outEquiv (K : Type*) [Field K] (i : Fin m) (d : ℕ) :
    Pair d ≃ (pairTerm K m d).Out i where
  toFun p := ⟨(p.val.1,i,p.val.2),pair_edge.mpr ⟨rfl,pair_ne p⟩⟩
  invFun e := ⟨(e.val.1,e.val.2.2),
    mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (pair_edge.mp e.property).2⟩⟩
  left_inv _ := rfl
  right_inv e := Subtype.ext (Prod.ext rfl (Prod.ext (pair_edge.mp e.property).1 rfl))

theorem pair_degree (K : Type*) [Field K] (hm : 0 < m) (hd : 2 ≤ d) :
    (pairTerm K m d).avgDegree = (d : ℝ)-1 := by
  have hq (i : Fin m) : (pairTerm K m d).q i = d*(d-1) :=
    (Fintype.card_congr (outEquiv K i d)).symm.trans (card_pair d)
  unfold Term.avgDegree
  simp only [hq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  field_simp

end Example

/-- The one-term case is sharp over every field, even in characteristic two. -/
theorem one_term_sharp (K : Type*) [Field K] (hm : 0 < m) (hd : 2 ≤ d) :
    ∃ t : Term m d K, Represents (fun _ : Fin 1 => t) ∧ t.avgDegree = (d : ℝ)-1 :=
  ⟨Example.pairTerm K m d, Example.pair_ok, Example.pair_degree K hm hd⟩
end SatRank
