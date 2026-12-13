import Overlap.Cover
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Extension.Linear

/-!
Matrices are over the arbitrary input field, including characteristic two.
The order on the Boolean cube is extended only to compute a determinant.
-/
open Finset
open scoped Classical
noncomputable section
namespace SatRank
variable {m d : ℕ} {K : Type*} [Field K]

private theorem rank_subadd {I : Type} [Fintype I] (A B : Matrix I I K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨v, rfl⟩
  exact Submodule.mem_sup.mpr ⟨_, ⟨v, rfl⟩, _, ⟨v, rfl⟩, rfl⟩

private theorem rank_sum_le {I J : Type} [Fintype I]
    (A : J → Matrix I I K) (W : Finset J) :
    (∑ j ∈ W, A j).rank ≤ ∑ j ∈ W, (A j).rank := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | @insert j W h ih =>
    rw [sum_insert h, sum_insert h]
    exact (rank_subadd _ _).trans (Nat.add_le_add_left ih _)

/-- Nonzero on the diagonal and zero off the order relation suffices. -/
private theorem full_rank (A : Matrix (Bits m) (Bits m) K)
    (ha : ∀ a b, A a b ≠ 0 ↔ a ≤ b) : A.rank = 2^m := by
  let I := LinearExtension (Bits m)
  let e : I ≃ Bits m := Equiv.refl _
  letI : Fintype I := Fintype.ofEquiv (Bits m) e.symm
  let B := A.submatrix e e
  have htri : B.BlockTriangular id := by
    intro a b h
    by_contra hn
    have le : e a ≤ e b := (ha _ _).mp hn
    have hw := (toLinearExtension (α := Bits m)).monotone (a := e a) (b := e b) le
    exact (not_le.mpr h) hw
  have hu : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular htri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (ha (e i) (e i)).mpr le_rfl)
  rw [← Matrix.rank_submatrix A e e, Matrix.rank_of_isUnit B hu, Fintype.card_congr e]
  simp [Bits]

private def keep (S : Finset (Fin m)) (x : Bits m) : ↥S → Bool := fun i => x i.val

private def fill (S : Finset (Fin m)) (v : ↥S → Bool) : Bits m :=
  fun i => if h : i ∈ S then v ⟨i,h⟩ else false

private theorem fill_keep {S : Finset (Fin m)} (x : Bits m) (i : Fin m) (hi : i ∈ S) :
    fill S (keep S x) i = x i := by simp [fill, keep, hi]

namespace Term
def mat (t : Term m d K) (s : Draw m d) : Matrix (Bits m) (Bits m) K :=
  Matrix.of fun a b => t.value (expose s a b)

/-- Condition on an assignment to the covering rows and columns.
The remaining factors separate even if their scopes overlap. -/
theorem rank_cover (t : Term m d K) (s : Draw m d) (R C : Finset (Fin m))
    (hc : ∀ i j, j ∈ t.nbr s i → i ∈ R ∨ j ∈ C) :
    (t.mat s).rank ≤ 2^(R.card + C.card) := by
  classical
  let J := (↥R → Bool) × (↥C → Bool)
  let p (k : Fin t.arity) := ∀ j, right s j ∈ t.scope k → j ∈ C
  let g (k : Fin t.arity) (a b : Bits m) :=
    t.factor k (fun u => expose s a b u.val)
  let X (a : Bits m) (v : ↥C → Bool) :=
    ∏ k, if p k then g k a (fill C v) else 1
  let Y (u : ↥R → Bool) (b : Bits m) :=
    ∏ k, if p k then 1 else g k (fill R u) b
  have sep (a b : Bits m) : X a (keep C b) * Y (keep R a) b = t.mat s a b := by
    unfold X Y
    rw [← prod_mul_distrib]
    change _ = ∏ k, g k a b
    refine prod_congr rfl ?_
    intro k _
    by_cases h : p k
    · rw [if_pos h, if_pos h, mul_one]
      apply congrArg (t.factor k)
      funext u
      rcases u with ⟨⟨i,j⟩, hU⟩
      by_cases hj : j = (s i).val.2
      · subst j
        simp only [expose, fill_keep b i (h i hU)]
      · simp [expose, hj]
    · rw [if_neg h, if_neg h, one_mul]
      have hp : ∀ i, left s i ∈ t.scope k → i ∈ R := by
        intro i hi
        by_contra hn
        apply h
        intro j hj
        apply Or.resolve_left (hc i j _) hn
        exact mem_filter.mpr ⟨mem_univ _, left_ne_right s i j, k, hi, hj⟩
      apply congrArg (t.factor k)
      funext u
      rcases u with ⟨⟨i,j⟩, hU⟩
      by_cases hj : j = (s i).val.1
      · subst j
        simp only [expose, fill_keep a i (hp i hU)]
      · simp [expose, hj]
  let A : Matrix (Bits m) J K := Matrix.of fun a w =>
    if keep R a = w.1 then X a w.2 else 0
  let B : Matrix J (Bits m) K := Matrix.of fun w b =>
    if keep C b = w.2 then Y w.1 b else 0
  have factorization : t.mat s = A * B := by
    ext a b
    rw [Matrix.mul_apply, sum_eq_single (keep R a, keep C b)]
    · simpa [A, B] using (sep a b).symm
    · rintro ⟨u,v⟩ _ huv
      by_cases hu : keep R a = u
      · have hv : keep C b ≠ v := fun hv => huv (Prod.ext hu.symm hv.symm)
        simp [B, hv]
      · simp [A, hu]
    · simp
  rw [factorization]
  apply (Matrix.rank_mul_le_left A B).trans
  apply A.rank_le_card_width.trans
  simp [J, pow_add]

theorem rank_le_matches (t : Term m d K) (s : Draw m d) :
    (t.mat s).rank ≤ t.matchCount s := by
  obtain ⟨R,C,L,f,hc,hs,hi,he⟩ := cover_matching (t.nbr s)
  exact (t.rank_cover s R C hc).trans ((Nat.pow_le_pow_right (by decide) hs).trans
    (t.subsets_le s L f hi he))
end Term

/-- On each draw the *same* restriction applies to the entire sum. -/
theorem draw_bound {T : ℕ} (terms : Fin T → Term m d K)
    (ok : ∀ z, (∑ j, (terms j).value z) ≠ 0 ↔ AtMostOne z)
    (s : Draw m d) : 2^m ≤ ∑ j, (terms j).matchCount s := by
  have h : (∑ j, (terms j).mat s).rank = 2^m := by
    apply full_rank
    intro a b
    rw [Matrix.sum_apply]
    exact (ok _).trans (expose_iff s a b)
  calc
    2^m = _ := h.symm
    _ ≤ _ := rank_sum_le (fun j => (terms j).mat s) univ
    _ ≤ _ := sum_le_sum fun j _ => (terms j).rank_le_matches s
end SatRank
