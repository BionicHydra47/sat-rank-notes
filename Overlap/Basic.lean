import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-!
A term has a finite family of arbitrary local functions. Scopes need not be
disjoint. Repeated occurrences of the same unordered pair incur no extra cost.
-/
open Finset
open scoped Classical
noncomputable section
namespace SatRank

abbrev Pos (m d : ℕ) := Fin m × Fin d
abbrev Input (m d : ℕ) := Pos m d → Bool
abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Pair (d : ℕ) := ↥((univ : Finset (Fin d)).offDiag)
abbrev Draw (m d : ℕ) := Fin m → Pair d

variable {m d : ℕ} {K : Type*}

def AtMostOne (z : Input m d) : Prop :=
  ∀ (i : Fin m) (x y : Fin d), z (i,x) = true → z (i,y) = true → x = y

theorem pair_ne (p : Pair d) : p.val.1 ≠ p.val.2 :=
  (mem_offDiag.mp p.property).2.2

theorem card_pair (d : ℕ) : Fintype.card (Pair d) = d * (d - 1) := by
  unfold Pair
  rw [Fintype.card_coe, offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub, Nat.mul_one]

def left (s : Draw m d) (i : Fin m) : Pos m d := (i, (s i).val.1)
def right (s : Draw m d) (i : Fin m) : Pos m d := (i, (s i).val.2)

theorem left_ne_right (s : Draw m d) (i j : Fin m) : left s i ≠ right s j := by
  intro h
  obtain ⟨rfl, he⟩ := Prod.mk.inj h
  exact pair_ne (s i) he

/-- Choose one row bit and one complemented column bit per group. -/
def expose (s : Draw m d) (a b : Bits m) : Input m d :=
  fun p => if p.2 = (s p.1).val.1 then a p.1
    else if p.2 = (s p.1).val.2 then !(b p.1) else false

@[simp] theorem expose_left (s : Draw m d) (a b : Bits m) (i : Fin m) :
    expose s a b (left s i) = a i := by simp [expose, left]

@[simp] theorem expose_right (s : Draw m d) (a b : Bits m) (i : Fin m) :
    expose s a b (right s i) = !(b i) := by
  simp [expose, right, (pair_ne (s i)).symm]

theorem expose_iff (s : Draw m d) (a b : Bits m) :
    AtMostOne (expose s a b) ↔ a ≤ b := by
  constructor
  · intro h i
    by_cases ha : a i = true
    · have hb : b i = true := by
        by_contra hn
        apply pair_ne (s i)
        apply h i
        · exact (expose_left s a b i).trans ha
        · rw [show (i,(s i).val.2) = right s i from rfl, expose_right]
          simp [hn]
      simp [hb]
    · simp [ha]
  · intro h i x y hx hy
    have hi : a i ≤ b i := h i
    simp only [expose] at hx hy
    split_ifs at hx hy <;> simp_all <;> exact False.elim ((by decide : ¬ (true : Bool) ≤ false) hi)

structure Term (m d : ℕ) (K : Type*) where
  arity : ℕ
  scope : Fin arity → Finset (Pos m d)
  factor : (k : Fin arity) → (↥(scope k) → Bool) → K

namespace Term

def value [CommMonoid K] (t : Term m d K) (z : Input m d) : K :=
  ∏ k, t.factor k (fun p => z p.val)

/-- Simple interaction graph, oriented for counting degrees. -/
def edge (t : Term m d K) (p q : Pos m d) : Prop :=
  p ≠ q ∧ ∃ k, p ∈ t.scope k ∧ q ∈ t.scope k

/-- One directed input pair with source in group i. -/
abbrev Out (t : Term m d K) (i : Fin m) :=
  {e : Fin d × Pos m d // t.edge (i, e.1) e.2}

def q (t : Term m d K) (i : Fin m) : ℕ := Fintype.card (t.Out i)

def nbr (t : Term m d K) (s : Draw m d) (i : Fin m) : Finset (Fin m) :=
  univ.filter fun j => t.edge (left s i) (right s j)

/-- A choice of outgoing edges for the rows in U, before sampling. -/
abbrev Pick (t : Term m d K) (U : Finset (Fin m)) := (i : ↥U) → t.Out i.val

def Fits (t : Term m d K) (s : Draw m d) {U : Finset (Fin m)} (e : t.Pick U) : Prop :=
  Function.Injective (fun i => (e i).val.2.1) ∧
    ∀ i, (s i.val).val.1 = (e i).val.1 ∧ (s (e i).val.2.1).val.2 = (e i).val.2.2

def ways (t : Term m d K) (s : Draw m d) (U : Finset (Fin m)) : ℕ :=
  (univ.filter (fun e : t.Pick U => t.Fits s e)).card

def matchCount (t : Term m d K) (s : Draw m d) : ℕ := ∑ U, t.ways s U

end Term
end SatRank
