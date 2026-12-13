import Overlap.Consequences

/-!
The two asymptotic examples in overlap.md. The bounds hold uniformly over
all representations at each sufficiently large input size, for fixed C and p.
-/
open Filter
open scoped Topology
noncomputable section
namespace SatRank
variable {K : Type*} [Field K] {C ε : ℝ}

/-- Uniform form of T^(-1/m) → 1 when 1 ≤ T ≤ C N^p and log N = o(m). -/
theorem polynomial_root {m : ℕ → ℕ} {N : ℕ → ℝ}
    (hm : Tendsto m atTop atTop) (hN : ∀ᶠ k in atTop, 0 < N k)
    (hsmall : Tendsto (fun k => Real.log (N k) / m k) atTop (𝓝 0))
    (p : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ T : ℕ, 0 < T → (T : ℝ) ≤ C * N k ^ p →
      1 - ε < (T : ℝ) ^ (-(m k : ℝ)⁻¹) ∧ (T : ℝ) ^ (-(m k : ℝ)⁻¹) ≤ 1 := by
  have hc : Tendsto (fun k => Real.log C / (m k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  have hub : Tendsto (fun k => Real.log C / (m k : ℝ) +
      (p : ℝ) * (Real.log (N k) / (m k : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using hc.add (hsmall.const_mul (p : ℝ))
  filter_upwards [hub.eventually (gt_mem_nhds hε), hN] with k hk hpos
  intro T hT hpoly
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have hl := Real.log_le_log ht hpoly
  rw [Real.log_mul hC.ne' (pow_ne_zero p hpos.ne'), Real.log_pow] at hl
  have hdiv := div_le_div_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (m k))
  rw [add_div, mul_div_assoc] at hdiv
  have hlt := hdiv.trans_lt hk
  rw [Real.rpow_def_of_pos ht, mul_neg, ← div_eq_mul_inv]
  constructor
  · exact lt_of_lt_of_le (by linarith) (Real.add_one_le_exp _)
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg
      (Real.log_nonneg (by exact_mod_cast hT)) (by positivity)))

private theorem log_ratio :
    Tendsto (fun k : ℕ => Real.log (k : ℝ) / k) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem square_ratio :
    Tendsto (fun k : ℕ => Real.log ((k : ℝ)*k) / k) atTop (𝓝 0) := by
  simp only [← sq, Real.log_pow, Nat.cast_ofNat, mul_div_assoc]
  simpa using log_ratio.const_mul 2

private theorem wide_ratio :
    Tendsto (fun k : ℕ => Real.log (((k^2 : ℕ) : ℝ) * ((2^k : ℕ) : ℝ)) /
      ((k^2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ =>
      2 * (Real.log (k : ℝ) / k) * (1/(k : ℝ)) + Real.log 2 * (1/(k : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((log_ratio.const_mul 2).mul tendsto_one_div_atTop_nhds_zero_nat).add
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.log 2))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  field_simp

omit [Field K] in
/-- A single dense term gives both an edge count and a read count, even
when the width guarantee is available only for that term. -/
private theorem count_of_degree {m d : ℕ} {b : ℝ} (hm : 0 < m) (hd : 2 ≤ d)
    (t : Term m d K) (h : b ≤ t.avgDegree) :
    b * ((m : ℝ)*d) ≤ 2 * (t.edgeCount : ℝ) ∧
    ∀ s : ℕ, 2 ≤ s → (∀ i, (t.scope i).card ≤ s) →
      b * ((m : ℝ)*d) ≤ ((s : ℝ)-1) * t.reads := by
  have hp : 0 < (m : ℝ)*d := by positivity
  constructor
  · rw [Term.degree_eq] at h
    exact (le_div_iff₀ hp).mp h
  · intro s hs hw
    have hbudget := Nat.cast_le (α := ℝ) |>.mpr (t.pair_budget hw)
    push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at hbudget
    unfold Term.avgDegree at h
    exact ((le_div_iff₀ hp).mp h).trans hbudget

private theorem dense_of_root {m d T : ℕ} (hm : 0 < m) (hd : 2 ≤ d)
    (t : Fin T → Term m d K) (ok : Represents t)
    (hr : 0 < T → 1 - ε / 2 < (T : ℝ) ^ (-(m : ℝ)⁻¹)) :
    ∃ j, ((d : ℝ)-1) * (1 - ε) ≤ (t j).avgDegree := by
  obtain ⟨j,hj⟩ := some_dense hm hd t ok
  have hp : 0 ≤ (d : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  refine ⟨j, le_trans (mul_le_mul_of_nonneg_left ?_ hp) hj⟩
  linarith [hr (Nat.zero_lt_of_lt j.isLt)]

/-- For m = d = k, one term needs at least N^(3/2) / (4(s-1)) reads. -/
theorem square_reads (p : ℕ) (hC : 0 < C) {s : ℕ} (hs : 2 ≤ s) :
    ∀ᶠ k : ℕ in atTop, ∀ (T : ℕ) (t : Fin T → Term k k K),
      Represents t → (T : ℝ) ≤ C * ((k : ℝ)*k)^p →
      (∀ j i, ((t j).scope i).card ≤ s) →
      ∃ j, ((k : ℝ)*k)^(3/2 : ℝ) / (4*((s : ℝ)-1)) ≤ ((t j).reads : ℝ) := by
  have hN : ∀ᶠ k : ℕ in atTop, 0 < (k : ℝ)*k := by
    filter_upwards [eventually_gt_atTop 0] with k hk using by positivity
  have hr := polynomial_root (m := fun k => k) tendsto_id hN square_ratio p hC
    (show (0 : ℝ) < (1/2)/2 by norm_num)
  filter_upwards [eventually_ge_atTop 2, hr] with k hk hroot
  intro T t ok hpoly hw
  have hk' : 0 < k := by omega
  obtain ⟨j,hj⟩ := dense_of_root (ε := 1/2) hk' hk t ok (fun ht => (hroot T ht hpoly).1)
  have hbudget := (count_of_degree hk' hk (t j) hj).2 s hs (hw j)
  have hpos : 0 < (s : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < s from hs))
  have hpow : ((k : ℝ)*k)^(3/2 : ℝ) = (k : ℝ)^3 := by
    rw [← sq, ← Real.rpow_natCast_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (3/2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨j, ?_⟩
  rw [hpow, div_le_iff₀ (by positivity)]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hbudget, mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (k : ℝ))]

/-- Convert the k-parametrized bound to N² / log² N using log N ≥ k log 2. -/
private theorem log_scale {k : ℕ} (hk : 1 ≤ k) {s r : ℝ} (hs : 0 < s)
    (hread : ((2 : ℝ)^k-1) * (1-1/2) * ((k : ℝ)^2*2^k) ≤ s*r) :
    let N := (k : ℝ)^2*2^k
    (Real.log 2)^2 / (4*s) * (N^2 / (Real.log N)^2) ≤ r := by
  let N := (k : ℝ)^2*2^k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (2 : ℝ) ≤ 2^k := by
    exact_mod_cast (show 2 ≤ 2^k from Nat.one_lt_two_pow (by omega))
  have hN : (2 : ℝ)^k ≤ N := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk1)
  have hlog := Real.log_le_log (by positivity) hN
  rw [Real.log_pow] at hlog
  have hpos : 0 < (k : ℝ) * Real.log 2 :=
    mul_pos (by positivity) (Real.log_pos (by norm_num))
  have hn : 0 < Real.log N := hpos.trans_le hlog
  have hsize : N * 2^k ≤ 4 * s * r := by
    change ((2 : ℝ)^k-1) * (1-1/2) * N ≤ s*r at hread
    linarith only [hread, mul_nonneg (sub_nonneg.mpr h2) (by unfold N; positivity : 0 ≤ N)]
  change (Real.log 2)^2 / (4*s) * (N^2 / (Real.log N)^2) ≤ r
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  calc
    _ = (N * 2^k) * ((k : ℝ) * Real.log 2)^2 := by unfold N; ring
    _ ≤ 4 * s * r * (Real.log N)^2 := mul_le_mul hsize
      (pow_le_pow_left₀ hpos.le hlog 2) (sq_nonneg _) (le_trans (by unfold N; positivity) hsize)
    _ = _ := by ring

/-- For m = k², d = 2^k, the very same term has nearly N(d-1)/2
distinct co-occurring pairs and, at bounded width, Ω(N² / log² N) reads. -/
theorem wide_pairs_and_reads (p : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (T : ℕ) (t : Fin T → Term (k^2) (2^k) K),
      let N := (k : ℝ)^2*2^k
      Represents t → (T : ℝ) ≤ C * N^p → ∃ j,
        (1-ε) * N * (2^k-1) / 2 ≤ ((t j).edgeCount : ℝ) ∧
        ∀ s : ℕ, 2 ≤ s → (∀ i, ((t j).scope i).card ≤ s) →
          (Real.log 2)^2 / (4*((s : ℝ)-1)) * (N^2 / (Real.log N)^2) ≤ ((t j).reads : ℝ) := by
  have hN : ∀ᶠ k : ℕ in atTop, 0 < ((k^2 : ℕ) : ℝ) * ((2^k : ℕ) : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with k hk using by positivity
  let δ := min ε (1/2)
  have hr := polynomial_root (m := fun k => k^2) (tendsto_pow_atTop (by decide))
    hN wide_ratio p hC (half_pos (show 0 < δ from lt_min hε (by norm_num)))
  filter_upwards [eventually_ge_atTop 1, hr] with k hk hroot
  intro T t
  dsimp only
  intro ok hpoly
  have hk' : 0 < k^2 := by positivity
  have hd : 2 ≤ 2^k := Nat.one_lt_two_pow (by omega)
  push_cast at hroot
  obtain ⟨j,hj⟩ := dense_of_root (ε := δ) hk' hd t ok (fun ht => by
    push_cast
    exact (hroot T ht hpoly).1)
  have hdeg : ∀ a : ℝ, δ ≤ a →
      (((2^k : ℕ) : ℝ)-1) * (1-a) ≤ (t j).avgDegree := by
    intro a ha
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ha _)
      (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ 2^k by omega)))) hj
  have hedge := (count_of_degree hk' hd (t j) (hdeg ε (min_le_left _ _))).1
  have hreads := (count_of_degree hk' hd (t j) (hdeg (1/2) (min_le_right _ _))).2
  push_cast at hedge hreads
  refine ⟨j, ?_, ?_⟩
  · linarith only [hedge]
  · intro s hs hw
    have hpos : 0 < (s : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < s from hs))
    exact log_scale hk hpos (hreads s hs hw)

end SatRank
