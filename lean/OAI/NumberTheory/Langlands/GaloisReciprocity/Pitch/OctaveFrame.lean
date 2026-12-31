module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Octave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Plateau

/-!
# Final geometry and weather comparison
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands

open Filter Real
open scoped Topology

variable {I : Type} {U : UFrame I}

lemma wide_of_len {l : ℝ} (hl : 0 < l) (b : I → Arc) (hb : ∀ᶠ i in U.f, l ≤ (b i).len) :
    Wide U b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/l)
  rw [div_lt_iff₀ hl] at hn
  rw [Wide, leO_iff]
  refine ⟨n, ?_⟩
  ultra
  filter_upwards [hb] with i hi
  rw [abs_one, abs_of_pos (b i).len_pos]
  exact hn.le.trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))

lemma wide_const (U : UFrame I) (b : Arc) : Wide U (fun _ => b) :=
  wide_of_len b.len_pos _ (Eventually.of_forall fun _ => le_rfl)

namespace Frame

open ArithmeticIntersections

variable (s : Frame U)

theorem eventually_M_ge (x : ℝ) : ∀ᶠ i in U.f, x ≤ (s i).M := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  filter_upwards [s.eventual_m_ge n] with _ h
  exact hn.le.trans (by unfold Scale.M; exact_mod_cast h)

theorem small {x : ℝ} (hx : 0 < x) :
    ∀ᶠ i in U.f, 1 / (s i).M ≤ x := by
  filter_upwards [s.eventually_M_ge (1/x), s.large] with i h hi
  rw [div_le_iff₀ hi.pos, mul_comm, ← div_le_iff₀ hx]
  exact h

/-- Any fixed final box is a physical medium box at every candidate. -/
lemma Center.mid {s : Frame U} {j} (hc : s.Center j) (b : Box) :
    s.Mid (fun i => physical (j i) b) := by
  filter_upwards [hc, s.large, s.eventually_M_ge (-b.band.lo),
    s.eventually_M_ge b.band.hi, s.small (mul_pos b.band.lower_pos b.pos),
    s.eventually_M_ge (b.band.upper * b.age)] with i hj h hl hr hf hg
  have m2 : (s i).M ≤ (s i).M ^ 2 := by nlinarith [h.one]
  have j1 : (s i).M ^ 65 ≤ j i := by unfold Scale.M; exact_mod_cast hj.1
  have j2 : (j i : ℝ) ≤ 2 * (s i).M ^ 65 := by unfold Scale.M; exact_mod_cast hj.2
  obtain ⟨lo,hi⟩ := drift_bounds (j i)
  constructor
  · simp only [physical, FBand.shift_lo]
    linarith [h.grows 65 70, h.grows 1 65, h.one]
  · simp only [physical, FBand.shift_hi]
    linarith [h.grows 1 65, h.one]
  · simp only [physical, shifted_lower]
    rw [← mul_assoc, div_mul_cancel₀ _ (octave_pos _).ne']
    exact (one_div_le_one_div_of_le h.pos m2).trans hf
  · simp only [physical, shifted_upper]
    rw [← mul_assoc, div_mul_cancel₀ _ (octave_pos _).ne']
    exact hg.trans m2

lemma physical_wide (U : UFrame I) (j : I → ℕ) (b : Box) :
    Wide U (fun i => (physical (j i) b).band) :=
  wide_of_len b.band.len_pos _ (Eventually.of_forall fun _ => by simp [physical])


private lemma depth_band (p : Nat.Primes) (a : Arc) (k : ℤ) :
    ∃ l r : ℝ, ∀ i,
      let x := drift ((s i).m^70)
      l + x ≤ ((s i).depth p a k).band.lo ∧
      ((s i).depth p a k).band.hi ≤ r + x := by
  refine ⟨a.lo + k * logPrime p - logPrime p, a.hi + k * logPrime p, ?_⟩
  intro i
  simp only [Scale.depth, Scale.deep, pitched, FBand.shift_lo, FBand.shift_hi,
    Int.cast_add]
  have l := phase_nonneg p ((s i).m^70)
  have r := phase_lt p ((s i).m^70)
  unfold phase at l r; constructor <;> linarith

private lemma depth_rate (p : Nat.Primes) (a : Arc) (k : ℤ) :
    ∃ L R : ℝ, 0 < L ∧ ∀ i,
      L ≤ ((s i).depth p a k).band.lower * octave ((s i).m^70) ∧
      ((s i).depth p a k).band.upper * octave ((s i).m^70) ≤ R := by
  obtain ⟨l,r,h⟩ := s.depth_band p a k
  refine ⟨exp l, exp r, exp_pos _, ?_⟩
  intro i
  obtain ⟨hl,hr⟩ := h i
  constructor
  · rw [← div_le_iff₀ (octave_pos _)]
    simpa [exp_add, drift, exp_neg, exp_log (octave_pos _), div_eq_mul_inv, FBand.lower]
      using exp_le_exp.mpr hl
  · rw [← le_div_iff₀ (octave_pos _)]
    simpa [exp_add, drift, exp_neg, exp_log (octave_pos _), div_eq_mul_inv, FBand.upper]
      using exp_le_exp.mpr hr

lemma mid_depth (p : Nat.Primes) (a : Arc) (k : ℤ) :
    s.Mid (fun i => (s i).depth p a k) := by
  obtain ⟨l,r,h⟩ := s.depth_band p a k
  obtain ⟨L,R,hL,h'⟩ := s.depth_rate p a k
  filter_upwards [s.large, s.eventually_M_ge (-l), s.eventually_M_ge r, s.small hL,
    s.eventually_M_ge (3*R)] with i hm hl hr hlo hhi
  obtain ⟨x,y⟩ := h i
  obtain ⟨x',y'⟩ := h' i
  obtain ⟨dx,dy⟩ := drift_bounds ((s i).m^70)
  rw [show (((s i).m^70:ℕ) : ℝ) = (s i).M^70 by unfold Scale.M; push_cast; rfl] at dx dy
  constructor
  · linarith [hm.grows 1 70, hm.one]
  · linarith [hm.grows 1 65, hm.grows 65 70, hm.one]
  · rw [Scale.depth_age, mul_left_comm]
    apply le_trans ((one_div_le_one_div_of_le hm.pos (by nlinarith [hm.one] :
      (s i).M ≤ (s i).M ^ 2)).trans hlo)
    rw [← one_mul L]
    exact mul_le_mul (by linarith [hm.one]) x' hL.le (by linarith [hm.one])
  · rw [Scale.depth_age, mul_left_comm]
    apply le_trans (b := (3 * (s i).M) * R)
    · exact mul_le_mul (by linarith [hm.one]) y'
        (mul_pos (FBand.upper_pos _) (octave_pos _)).le (by linarith [hm.one])
    · linarith [mul_le_mul_of_nonneg_left hhi hm.pos.le]

lemma wide_depth (p : Nat.Primes) (a : Arc) (k : ℤ) :
    Wide U (fun i => ((s i).depth p a k).band) :=
  wide_of_len a.len_pos _ (Eventually.of_forall fun _ => by simp [Scale.depth])

lemma depth_margin (p : Nat.Primes) (a : Arc) (k : ℤ) (D : ℝ) :
    ∀ᶠ i in U.f,
      (s i).Q ((s i).m^70) +
          max (overhead p D a 0) (overhead p D a ((s i).deep p k)) ≤
        ((s i).depth p a k).age ∧
      ((s i).depth p a k).age ≤ 3 * (s i).Q ((s i).m^70) := by
  obtain ⟨L,R,hL,h⟩ := s.depth_rate p a k
  filter_upwards [s.large, s.eventually_M_ge (overhead p D a 0),
    s.eventually_M_ge (D / (logPrime p * L))] with i hm h0 hk
  have hp := logPrime_pos p
  have hy : 1 ≤ octave ((s i).m^70) := octave_zero ▸ octave_mono (Nat.zero_le _)
  have hmax :
      max (overhead p D a 0) (overhead p D a ((s i).deep p k)) ≤ (s i).Q ((s i).m^70) := by
    apply max_le (h0.trans (le_mul_of_one_le_right hm.pos.le hy))
    rw [div_le_iff₀ (mul_pos hp hL)] at hk
    rw [overhead, div_le_iff₀ (mul_pos hp (FBand.lower_pos _)), mul_assoc,
      mul_left_comm (octave _), mul_comm (octave _)]
    exact hk.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h i).1 hp.le) hm.pos.le)

  unfold Scale.Q at hmax
  rw [Scale.depth_age, Scale.Q]
  constructor
  · linarith only [hmax, hy]
  · rw [← mul_assoc 3]
    exact mul_le_mul_of_nonneg_right (by linarith [hm.one]) (octave_pos _).le

lemma guard (p : Nat.Primes) (j : I → ℕ) {a : Arc} (ha : a.len ≤ finalBandwidth) :
    ∃ r, ∀ᶠ i in U.f, (s i).Guarded (phased p (j i) a) r := by
  have : ∃ x, Tendsto (fun i => phase p (j i)) U.f (𝓝 x) := by
    obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := 0) (b := logPrime p)).ultrafilter_le_nhds
      (U.ultra.map fun i => phase p (j i)) (by
        rw [le_principal_iff]
        exact (Eventually.of_forall (f := U.f)
          (p := fun i => phase p (j i) ∈ Set.Icc 0 (logPrime p))
          fun i => ⟨phase_nonneg _ _, (phase_lt _ _).le⟩))
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := this
  unfold FBand.len finalBandwidth at ha
  let r : Arc := ⟨a.lo + x - 0.004, a.hi + x + 0.004,
    by linarith [a.lt], by unfold bandwidth; linarith⟩
  refine ⟨r, ?_⟩
  filter_upwards [s.small (by norm_num : (0:ℝ) < 0.001), s.small a.len_pos,
    Metric.tendsto_nhds.mp hx 0.001 (by norm_num)] with i hi hi' hi''
  rw [Real.dist_eq, abs_lt] at hi''
  constructor
  · simp only [r,phased,FBand.shift_lo]; linarith
  · simp only [r,phased,FBand.shift_hi]; linarith
  · simpa using hi'


lemma _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scale.Candidate.early {t : Scale} {j}
    (hj : t.Candidate j) (ht : t.Large) :
    octave t.m * t.M ≤ octave j := by
  have he : t.M ≤ octave t.m := by
    unfold Scale.M octave
    exact_mod_cast (Nat.lt_two_pow_self (n := t.m)).le
  have h2 : t.m + t.m ≤ t.m ^ 65 := by
    have h : t.M + t.M ≤ t.M^65 := by linarith [ht.grows 1 65,ht.one]
    unfold Scale.M at h; exact_mod_cast h
  calc octave t.m * t.M
    _ ≤ octave t.m * octave t.m :=
      mul_le_mul_of_nonneg_left he (octave_pos _).le
    _ ≤ _ := by rw [← octave_add]; exact octave_mono (h2.trans hj.1)

lemma compare {w : I → Weather} {j : I → ℕ}
    (hj : s.Center j) (hw : s.Valid w) (hf : s.Fair j w)
    (p : Nat.Primes) (a : Arc) {D : ℝ} (hD : 0 ≤ D)
    (guard : ∀ᶠ i in U.f, (s i).Guarded (phased p (j i) a) (w i).root)
    (rate : ∀ᶠ i in U.f, (w i).overhead = overhead p D)
    (k l : ℤ) {x y : ℝ} (hx : 0 < x) (hd : ∃ n, y = octave n * x) :
    Tendsto (fun i =>
      (w i).price (phased p (j i) a) (current p (j i)+k) (octave (j i) * x) -
      (w i).price (phased p (j i) a) (current p (j i)+l) (octave (j i) * y))
      U.f (𝓝 0) := by

  obtain ⟨n,hn⟩ := hd
  have yp : 0 < y := hn ▸ mul_pos (octave_pos _) hx
  let K := max (overhead p D a 0) (max (overhead p D a k) (overhead p D a l))
  have K0 : 0 ≤ K := le_trans (div_nonneg hD (mul_pos (logPrime_pos p)
    ((pitched p a 0).lower_pos)).le) (le_max_left _ _)
  let B := 32 / (x * a.len) + 2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hj,hw,hf,guard,rate,s.large, s.eventually_M_ge (2*K), s.small hx,
    s.eventually_M_ge (2*y), s.eventually_M_ge (B/ε + 1),
    s.eventual_m_ge n, s.eventually_M_ge (K/y)]
    with i hj' hw' hf' hg' hr' hi hK' hx' hy' hε' hn' hKY
  have qp := octave_pos (j i)
  have bound : B / (s i).M < ε := by
    rw [div_lt_iff₀ hi.pos, mul_comm, ← div_lt_iff₀ hε]; linarith only [hε']
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt (hw'.compare hi hf' hg' _ _ (mul_nonneg qp.le K0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · apply lt_of_eq_of_lt _ bound
    rw [phased_len, Scale.Q]
    have := hi.pos; have := a.len_pos
    unfold B; field_simp; ring
  · rw [Scale.Q, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hK' qp.le]
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ((div_le_iff₀ yp).mp hKY) qp.le
  · rw [hr']
    exact (root_overhead p _ a hD).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) qp.le)

  · rw [hr', overhead_current]
    exact mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) qp.le
  · rw [hr', overhead_current]
    exact mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) qp.le
  · rw [hn]; exact ⟨n,hn',mul_left_comm _ _ _⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hx' qp.le)
    rw [mul_one_div, le_div_iff₀ hi.pos]
    exact hj'.early hi
  · rw [Scale.Q, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hy' qp.le]

end Frame
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
