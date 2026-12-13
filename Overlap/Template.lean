import Overlap.Basic

/-! The actual three-literal clauses of the sequential at-most-one gadget.
The variables of the assignment are distinct from the external sign input. -/
open Finset
open scoped Classical
noncomputable section
namespace SatRank.CNF

abbrev Var (m d : ℕ) := Fin 3 ⊕ (Bool × Pos m d)
abbrev Forbidden := {p : Bool × Bool × Bool // p ≠ (false, false, false)}
abbrev Slot (m d : ℕ) :=
  Forbidden ⊕ ((Bool × Pos m d) ⊕ (Bool × Pos m (d-1)))
abbrev Literal (m d : ℕ) := Var m d × Bool
abbrev Triple (m d : ℕ) := Literal m d × Literal m d × Literal m d

variable {m d : ℕ}
def X (i : Fin m) (j : Fin d) : Var m d := .inr (false, i, j)
def Y (i : Fin m) (j : Fin d) : Var m d := .inr (true, i, j)
def prev (j : Fin (d-1)) : Fin d := ⟨j.val, by omega⟩
def nextPos (j : Fin (d-1)) : Fin d := ⟨j.val + 1, by omega⟩

/-- A Boolean polarity is the value that makes the literal true. -/
def clause (z : Input m d) : Slot m d → Triple m d
  | .inl p =>
    ((.inl 0, !p.val.1), (.inl 1, !p.val.2.1), (.inl 2, !p.val.2.2))
  | .inr (.inl (false,i,j)) =>
    ((X i j, true), (.inl 0, true), (.inl 1, z (i,j)))
  | .inr (.inl (true,i,j)) =>
    ((X i j, false), (Y i j, true), (.inl 0, true))
  | .inr (.inr (false,i,k)) =>
    ((Y i (prev k), false), (Y i (nextPos k), true), (.inl 0, true))
  | .inr (.inr (true,i,k)) =>
    ((Y i (prev k), false), (X i (nextPos k), false), (.inl 0, true))

def Holds (v : Var m d → Bool) (c : Triple m d) : Prop :=
  v c.1.1 = c.1.2 ∨ v c.2.1.1 = c.2.1.2 ∨ v c.2.2.1 = c.2.2.2

def Satisfiable (z : Input m d) : Prop := ∃ v, ∀ s, Holds v (clause z s)

theorem size (m d : ℕ) (hd : 2 ≤ d) :
    Fintype.card (Var m d) = 2*(m*d)+3 ∧
    Fintype.card (Slot m d) = 4*(m*d)-2*m+7 := by
  have hp : Fintype.card Forbidden = 7 := by decide
  simp only [Var, Slot, Pos, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, hp, Nat.mul_sub, Nat.mul_one]
  have h := Nat.mul_le_mul_left m hd
  omega

theorem distinct (z : Input m d) (s : Slot m d) :
    let c := clause z s
    c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1 := by
  have hn (k : Fin (d-1)) : prev k ≠ nextPos k :=
    fun h => Nat.ne_of_lt (Nat.lt_succ_self k.val) (congrArg Fin.val h)
  rcases s with p | (⟨b,i,j⟩ | ⟨b,i,k⟩)
  · simp [clause]
  · cases b <;> simp [clause, X, Y]
  · cases b <;> simp [clause, X, Y, hn]

/-- Exactly the third sign of the designated clause reads each input bit. -/
theorem input_sign (z : Input m d) (p : Pos m d) :
    (clause z (.inr (.inl (false,p)))).2.2 = (.inl 1, z p) := by
  cases p
  rfl

/-- All other literal data are fixed across sign inputs. -/
theorem fixed_template (z w : Input m d) (s : Slot m d) :
    let c := clause z s
    let c' := clause w s
    c.1 = c'.1 ∧ c.2.1 = c'.2.1 ∧ c.2.2.1 = c'.2.2.1 ∧
      (c.2.2.2 ≠ c'.2.2.2 → ∃ p, s = .inr (.inl (false,p)) ∧ z p ≠ w p) := by
  rcases s with p | (⟨b,i,j⟩ | ⟨b,i,k⟩)
  · simp [clause]
  · cases b <;> simp [clause]
  · cases b <;> simp [clause]

private theorem forced {z : Input m d} {v : Var m d → Bool}
    (hv : ∀ s, Holds v (clause z s)) :
    v (.inl 0) = false ∧ v (.inl 1) = false ∧ v (.inl 2) = false := by
  by_contra h
  have hn : (v (.inl 0), v (.inl 1), v (.inl 2)) ≠ (false,false,false) := by
    simpa only [Ne, Prod.mk.injEq] using h
  have hh := hv (.inl ⟨_,hn⟩)
  simp [Holds, clause] at hh

private theorem sound {z : Input m d} (h : Satisfiable z) : AtMostOne z := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨hb,hc,-⟩ := forced hv
  intro i
  have hx (j) (hz : z (i,j) = true) : v (X i j) = true := by
    have hj := hv (.inr (.inl (false,i,j)))
    simpa [Holds, clause, hb,hc,hz] using hj
  have start (j) (hz : z (i,j) = true) : v (Y i j) = true := by
    have hj := hv (.inr (.inl (true,i,j)))
    simpa [Holds, clause, hb, hx j hz] using hj
  have step (k : Fin (d-1)) (hy : v (Y i (prev k)) = true) :
      v (Y i (nextPos k)) = true := by
    have hk := hv (.inr (.inr (false,i,k)))
    simpa [Holds, clause, hy, hb] using hk
  have excl (j l : Fin d) (hjl : j < l) (hj : z (i,j) = true) (hl : z (i,l) = true) :
      False := by
    have reach (n : ℕ) (hjn : j.val ≤ n) (hn : n < d) :
        v (Y i ⟨n, hn⟩) = true := by
      induction n, hjn using Nat.le_induction with
      | base => exact start j hj
      | succ n _ ih => exact step ⟨n, by omega⟩ (ih (by omega))
    let k : Fin (d-1) := ⟨l.val-1, by omega⟩
    have hprev : v (Y i (prev k)) = true := reach (l.val-1) (by omega) (by omega)
    have hn : nextPos k = l := by
      apply Fin.ext
      simp only [nextPos, k]
      omega
    have hk := hv (.inr (.inr (true,i,k)))
    simp [Holds, clause, hprev, hn, hx l hl, hb] at hk
  intro j l hj hl
  exact le_antisymm (le_of_not_gt fun h => excl l j h hl hj)
    (le_of_not_gt fun h => excl j l h hj hl)

private theorem complete {z : Input m d} (h : AtMostOne z) : Satisfiable z := by
  let seen (i : Fin m) (j : Fin d) := ∃ x, x ≤ j ∧ z (i,x) = true
  let v : Var m d → Bool
    | .inl _ => false
    | .inr (false,p) => z p
    | .inr (true,i,j) => decide (seen i j)
  refine ⟨v, ?_⟩
  rintro (⟨⟨a,b,c⟩,hne⟩ | (⟨b,i,j⟩ | ⟨b,i,k⟩))
  · cases a <;> cases b <;> cases c <;> simp [Holds,clause,v]
    exact hne rfl
  · cases b
    · cases hz : z (i,j) <;> simp [Holds,clause,v,X,hz]
    · by_cases hz : z (i,j) = true
      · have hs : seen i j := ⟨j,le_rfl,hz⟩
        simp [Holds,clause,v,X,Y,hs]
      · simp [Holds,clause,v,X,Y,hz]
  · have hk : prev k < nextPos k := Nat.lt_succ_self k.val
    by_cases hs : seen i (prev k)
    · obtain ⟨x,hx,hz⟩ := hs
      have hs' : seen i (prev k) := ⟨x,hx,hz⟩
      have he : seen i (nextPos k) := ⟨x, hx.trans hk.le,hz⟩
      have hn : z (i,nextPos k) ≠ true := fun ht =>
        (ne_of_lt (hx.trans_lt hk)) (h i x (nextPos k) hz ht)
      cases b <;> simp [Holds,clause,v,X,Y,hs',he,hn]
    · cases b <;> simp [Holds,clause,v,X,Y,hs]

theorem satisfiable_iff (z : Input m d) : Satisfiable z ↔ AtMostOne z :=
  ⟨sound,complete⟩

end SatRank.CNF
