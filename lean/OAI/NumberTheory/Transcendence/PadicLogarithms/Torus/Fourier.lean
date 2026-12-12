module

public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Finite Fourier averaging

We need a scalar tool to replace large-disk holomorphic entries by
period-one waves. Roughly, one may average shifts by `L` consecutive
integers, with holomorphic weights summing to one, and replace the
result with an exponentially precise period-one Fourier approximation
of bandwidth proportional to log precision divided by `L`. See
`averaging`.

The average acts as a periodizer with a cutoff. At scale `L`, expand
in powers of `exp(2 π i z) - 1` (by iterated divided differences),
with remainder bounded by that variable to the corresponding power
times a geometric factor. The cutoff uses high powers of a fixed
Fejér kernel to offset this. Add a second, finer mesh of nearby
shifts in the cutoff to ensure the exact sum-to-one identity. By
working with finite sums throughout, we avoid contour integrals or
infinite series estimates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier

open Complex Finset

def freq (k : ℤ) (z : ℂ) : ℂ := exp (tatePeriod * k * z)

@[simp] theorem freq_zero (z : ℂ) : freq 0 z = 1 := by simp [freq]

theorem freq_add (k j : ℤ) (z : ℂ) :
    freq (k+j) z = freq k z * freq j z := by
  simp [freq, mul_add, add_mul, exp_add]

theorem freq_nat (k : ℕ) (z : ℂ) :
    freq k z = freq 1 z ^ k := by
  simp [freq, ← exp_nat_mul]; congr 1; ring

abbrev band (n : ℕ) := Icc (-(n:ℤ)) (n:ℤ)

def Trig (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ z, f z = ∑ k ∈ band n, c k * freq k z

namespace Trig

variable {n m : ℕ} {f g : ℂ → ℂ}

theorem differentiable (hf : Trig n f) : Differentiable ℂ f := by
  rcases hf with ⟨c,hc⟩
  rw [funext hc]
  unfold freq
  fun_prop

theorem eq_const (hf : Trig 0 f) (z : ℂ) : f z = f 0 := by
  rcases hf with ⟨c,hc⟩
  simp [hc, band]

theorem zero : Trig n (fun _ => 0) := ⟨fun _ => 0, by simp⟩

theorem atom (c : ℂ) {k : ℤ} (hk : k ∈ band n) :
    Trig n (fun z => c * freq k z) :=
  ⟨fun i => if i = k then c else 0, by simp [ite_mul, hk]⟩

theorem const (c : ℂ) : Trig n (fun _ => c) := by
  simpa using atom (n := n) c (k := 0) (by simp [band])

theorem add (hf : Trig n f) (hg : Trig n g) : Trig n (fun z => f z + g z) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  exact ⟨fun k => c k + d k, by simp [hc, hd, add_mul, sum_add_distrib]⟩

theorem sum {ι : Type*} {s : Finset ι} {x : ι → ℂ → ℂ} (hx : ∀ i ∈ s, Trig n (x i)) :
    Trig n (fun z => ∑ i ∈ s, x i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact add (hx i (mem_insert_self ..)) (ih (fun _ hj => hx _ (mem_insert_of_mem hj)))

theorem mono (hf : Trig n f) (h : n ≤ m) : Trig m f := by
  rcases hf with ⟨c,hc⟩
  rw [funext hc]
  refine sum fun k hk => atom (c k) ?_
  rw [mem_Icc] at hk ⊢
  omega

theorem const_mul (hf : Trig n f) (b : ℂ) : Trig n (fun z => b * f z) := by
  rcases hf with ⟨c,hc⟩
  exact ⟨fun k => b * c k, by simp [hc, mul_sum, mul_assoc]⟩

theorem mul (hf : Trig n f) (hg : Trig m g) : Trig (n+m) (fun z => f z * g z) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  simp only [hc, hd, sum_mul]
  simp only [mul_sum]
  refine sum fun i hi => sum fun j hj => ?_
  simp only [mul_mul_mul_comm (c i) _ (d j), ← freq_add]
  refine atom _ ?_
  rw [mem_Icc] at hi hj ⊢
  omega

theorem pow (hf : Trig n f) (k : ℕ) : Trig (n*k) (fun z => f z ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul hf

theorem shift (hf : Trig n f) (w : ℂ) : Trig n (fun z => f (z+w)) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨fun k => c k * freq k w, fun z => ?_⟩
  dsimp only
  rw [add_comm, hc]
  simp [freq, mul_add, exp_add, mul_assoc]

theorem neg (hf : Trig n f) : Trig n (fun z => f (-z)) := by
  rcases hf with ⟨c,hc⟩
  have h (k : ℤ) (z : ℂ) : freq k (-z) = freq (-k) z := by simp [freq]
  simp only [hc, h]
  refine sum fun i hi => atom _ ?_
  rw [mem_Icc] at hi ⊢
  omega

end Trig

/-! ### Frequency division -/

theorem freq_one_eq_one (z : ℂ) :
    freq 1 z = 1 ↔ ∃ k : ℤ, z = k := by
  simp only [freq, Int.cast_one, mul_one, exp_eq_one_iff]
  change (∃ k : ℤ, tatePeriod * z = k * tatePeriod) ↔ _
  simp_rw [mul_comm _ tatePeriod, mul_right_inj' tatePeriod_ne_zero]

theorem Trig.divide {f : ℂ → ℂ} {n L : ℕ} (hf : Trig n f) (hL : 0 < L) :
    Trig (n/L) (fun z => ∑ i ∈ range L, f ((z+i)/L)) := by
  rcases hf with ⟨c,hc⟩
  have he (k : ℤ) (z : ℂ) (i : ℕ) :
      freq k ((z+i)/L) = freq k (z/L) * freq 1 (k/L) ^ i := by
    simp only [freq, ← exp_nat_mul, ← exp_add, Int.cast_one]
    congr 1; ring
  simp only [hc, he, ← mul_assoc]
  simp_rw [sum_comm (s := range L), ← mul_sum]
  refine Trig.sum fun k hk => ?_
  by_cases h : freq 1 (k/L) = 1
  · simp only [h, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    obtain ⟨j,hj⟩ := (freq_one_eq_one _).mp h
    have hz (z : ℂ) : c k * freq k (z/L) * L = (L * c k) * freq j z := by
      unfold freq; rw [← hj, show tatePeriod * k * (z/L) = tatePeriod * (k/L) * z by ring]
      ring
    simp only [hz]
    apply Trig.atom
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hj' : k = j * (L : ℤ) := by exact_mod_cast (div_eq_iff hL').mp hj
    rw [mem_Icc] at hk ⊢
    have hk' : k.natAbs ≤ n := by omega
    have : j.natAbs ≤ n/L :=
      (Nat.le_div_iff_mul_le hL).mpr (by simpa [hj', Int.natAbs_mul] using hk')
    omega
  · have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have he' : freq 1 (k/L) ^ L = 1 := by
      rw [freq, ← exp_nat_mul, show (L:ℂ) * _ = k * tatePeriod by push_cast; field_simp,
        exp_int_mul, exp_tatePeriod, one_zpow]
    simp only [geom_sum_eq h, he', sub_self, zero_div, mul_zero]
    exact Trig.zero

/-! ### Local approximation by waves -/

open Metric

def disk := closedBall (0 : ℂ) (3/4)

theorem center : 0 ∈ disk := by norm_num [disk]

def gap (z : ℂ) : ℂ := freq 1 z - 1

theorem gapTrig : Trig 1 gap := by
  have h := Trig.atom (n := 1) 1 (k := 1) (by decide)
  unfold gap
  simpa [sub_eq_add_neg] using h.add (Trig.const (-1))

@[simp] theorem gap_zero : gap 0 = 0 := by simp [gap, freq]

theorem gap_ne {z : ℂ} (hz : z ∈ disk) (h : z ≠ 0) : gap z ≠ 0 := by
  intro he
  obtain ⟨k,rfl⟩ := (freq_one_eq_one z).mp (sub_eq_zero.mp he)
  have hh : |k| < 1 := by
    simp [disk, Complex.norm_intCast] at hz
    exact_mod_cast hz.trans_lt (by norm_num : (3:ℝ)/4 < 1)
  rw [abs_lt] at hh
  exact h (by rw [show k = 0 by omega, Int.cast_zero])

def divideDiff (f : ℂ → ℂ) (z : ℂ) := dslope f 0 z / dslope gap 0 z

theorem divideDiff_eq (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    divideDiff f z = (f z - f 0) / gap z := by
  simp [divideDiff, dslope_of_ne _ hz, slope, mul_div_mul_left _ _ (inv_ne_zero hz)]

theorem divideDiff_spec (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ disk) :
    divideDiff f z * gap z = f z - f 0 := by
  by_cases h : z = 0
  · simp [h]
  rw [divideDiff_eq _ h, div_mul_cancel₀ _ (gap_ne hz h)]

theorem divideDiff_diff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) :
    DifferentiableOn ℂ (divideDiff f) disk := by
  have h0 : disk ∈ nhds 0 := closedBall_mem_nhds _ (by norm_num)
  refine ((differentiableOn_dslope h0).mpr hf).div
    ((differentiableOn_dslope h0).mpr gapTrig.differentiable.differentiableOn) ?_
  intro z hz
  by_cases h : z = 0
  · rw [h, dslope_same]
    unfold gap freq
    have hd : HasDerivAt (fun z => exp (tatePeriod*z)) tatePeriod 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul tatePeriod).cexp
    simp [hd.deriv]
  · simp [dslope_of_ne _ h, slope, h, gap_ne hz h]

structure Bounded (B : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f disk
  le : ∀ z ∈ disk, ‖f z‖ ≤ B

theorem Bounded.nonneg {B : ℝ} {f : ℂ → ℂ} (h : Bounded B f) : 0 ≤ B :=
  (norm_nonneg _).trans (h.le 0 center)

theorem divideDiff_bound :
    ∃ C > (0 : ℝ), ∀ B f, Bounded B f → Bounded (B*C) (divideDiff f) := by
  have hr : (3:ℝ)/4 ≠ 0 := by norm_num
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : ℂ) (3/4)).exists_bound_of_continuousOn
    (gapTrig.differentiable.continuous.continuousOn.inv₀ (fun z hz =>
      gap_ne (sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr)))
  refine ⟨2 * max C 1, by positivity, fun B f h => ⟨divideDiff_diff h.diff, fun z hz => ?_⟩⟩
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((divideDiff_diff h.diff).diffContOnCl_ball Set.Subset.rfl) ?_
    (by rwa [closure_ball _ hr])
  rw [frontier_ball _ hr]
  intro x hx
  rw [divideDiff_eq _ (ne_of_mem_sphere hx hr), div_eq_mul_inv, norm_mul]
  have hss := (norm_sub_le _ _).trans
    (add_le_add (h.le _ (sphere_subset_closedBall hx)) (h.le _ center))
  exact (mul_le_mul hss ((hC x hx).trans (le_max_left _ 1)) (norm_nonneg _)
    (add_nonneg h.nonneg h.nonneg)).trans_eq (by ring)

theorem local_approx :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) B f, Bounded B f →
    ∃ p, Trig n p ∧ ∀ z ∈ disk, ‖f z - p z‖ ≤ B * (C * ‖gap z‖)^n := by
  obtain ⟨C,hC,h⟩ := divideDiff_bound
  refine ⟨C,hC, ?_⟩
  intro n
  induction n with
  | zero =>
    intro B f hf
    exact ⟨_, Trig.zero, by simpa using hf.le⟩
  | succ n ih =>
    intro B f hf
    obtain ⟨p,hp,hz⟩ := ih _ _ (h _ _ hf)
    refine ⟨_, (Trig.const (f 0)).add (hp.mul gapTrig), fun z hz' => ?_⟩
    rw [← sub_sub, ← divideDiff_spec _ hz', ← sub_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hz z hz') (norm_nonneg _)).trans_eq (by ring)

/-! ### Fixed cutoff -/

open scoped ComplexConjugate ComplexOrder

def dirichlet (m : ℕ) (z : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ k ∈ range m, freq k z

def fejer (m : ℕ) (z : ℂ) : ℂ :=
  dirichlet m z * dirichlet m (-z)

theorem fejer_trig (m : ℕ) : Trig (m+m) (fejer m) := by
  have hd : Trig m (dirichlet m) := by
    unfold dirichlet
    simp only [mul_sum]
    refine Trig.sum fun i hi => Trig.atom _ ?_
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  exact hd.mul hd.neg

theorem fejer_nonneg (m : ℕ) (x : ℝ) : 0 ≤ fejer m x := by
  have he : dirichlet m (-x) = conj (dirichlet m x) := by
    simp [dirichlet, freq, ← exp_conj, tatePeriod, map_ofNat]
  rw [fejer, he, mul_conj]
  exact_mod_cast normSq_nonneg _

theorem fejer_one {m : ℕ} (hm : 0 < m) : fejer m 0 = 1 := by
  have : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [fejer, dirichlet, freq, this]

theorem norm_freq (k : ℤ) (x : ℝ) : ‖freq k x‖ = 1 := by
  simp [freq, norm_exp, tatePeriod]

theorem norm_dirichlet {m : ℕ} (hm : 0 < m) (x : ℝ) : ‖dirichlet m x‖ ≤ 1 := by
  rw [dirichlet, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (norm_sum_le ..).trans_eq (by simp [norm_freq])

theorem fejer_le {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ‖gap x‖ * ‖fejer m x‖ ≤ 2 / m := by
  rw [fejer, norm_mul, ← ofReal_neg, ← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) (norm_dirichlet hm _)).trans ?_
  rw [← norm_mul, dirichlet, mul_left_comm, gap]
  simp only [freq_nat]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_geom_sum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le ..).trans_eq (by simp [norm_freq]; norm_num)) (by positivity)

theorem cutoff {C : ℝ} (hC : 0 < C) :
    ∃ (m : ℕ), 0 < m ∧ ∃ δ > (0 : ℝ),
    ∀ (x : ℝ), |x| ≤ 1/2 → ∀ (z t : ℂ), ‖z-x‖ ≤ δ → ‖t‖ ≤ δ →
      z ∈ disk ∧ C * ‖gap z‖ * ‖fejer m (z+t)‖ ≤ 1/4 := by
  obtain ⟨m,hm'⟩ := exists_nat_gt (8*C)
  have hmp : (0:ℝ) < m := by linarith
  have hm : 0 < m := by exact_mod_cast hmp
  let K := (fun x : ℝ => ((x:ℂ), (0:ℂ))) '' Set.Icc (-(1/2)) (1/2)
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  let U := {p : ℂ × ℂ | ‖p.1‖ < 3/4} ∩ {p | C * ‖gap p.1‖ * ‖fejer m (p.1+p.2)‖ < 1/4}
  have hU : IsOpen U := by
    have := gapTrig.differentiable.continuous
    have := (fejer_trig m).differentiable.continuous
    apply IsOpen.inter <;> exact isOpen_lt (by fun_prop) continuous_const
  have hs : K ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
      add_zero, mul_assoc]
    refine ⟨(abs_le.mpr hx).trans_lt (by norm_num),
      (mul_le_mul_of_nonneg_left (fejer_le hm x) hC.le).trans_lt ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ hmp]; linarith
  obtain ⟨δ,hδ,hu⟩ := hK.exists_cthickening_subset_open hU hs
  refine ⟨m,hm,δ,hδ,fun x hx z t hz ht => ?_⟩
  have hxt : ((x:ℂ),(0:ℂ)) ∈ K := ⟨x, abs_le.mp hx, rfl⟩
  obtain ⟨h,h'⟩ := hu (mem_cthickening_of_dist_le (z,t) _ _ _ hxt
    (by simpa [Prod.dist_eq, dist_eq_norm] using And.intro hz ht))
  exact ⟨mem_closedBall_zero_iff.mpr h.le, h'.le⟩

/-! ### Centered shifts -/

def offset (L i : ℕ) : ℤ := i - (L/2:ℕ)

theorem two_offset {L i : ℕ} (hi : i ∈ range L) :
    2 * |offset L i| ≤ L := by
  rw [mem_range] at hi
  unfold offset
  cases abs_cases ((i:ℤ) - (L/2:ℕ)) <;> omega

theorem offset_le {L i : ℕ} (hi : i ∈ range L) : |offset L i| ≤ L := by
  have := two_offset hi
  omega

def point (L i : ℕ) (z : ℂ) : ℂ := (z + offset L i) / L

def periodize (L : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range L, f (point L i z)

theorem Trig.periodize {L n : ℕ} {f : ℂ → ℂ} (hf : Trig n f) (hL : 0 < L) :
    Trig (n/L) (periodize L f) := by
  unfold Fourier.periodize point offset
  simp only [Int.cast_sub, Int.cast_natCast]
  simp only [sub_eq_add_neg]
  have hr (a b c : ℂ) : a + (b + -c) = a + -c + b := by abel
  simp_rw [hr]
  exact (hf.divide hL).shift _

def mesh (L Q : ℕ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∑ j ∈ range Q, f (x + j / Q / L)

theorem Trig.mesh {n : ℕ} {f : ℂ → ℂ} (hf : Trig n f) (L Q : ℕ) :
    Trig n (mesh L Q f) :=
  Trig.sum fun _ _ => hf.shift _

theorem const_total {L Q n : ℕ} {f : ℂ → ℂ} (hf : Trig n f)
    (hL : 0 < L) (hQ : n / L < Q) (z : ℂ) :
    periodize L (mesh L Q f) z = periodize L (mesh L Q f) 0 := by
  have hQ' : 0 < Q := Nat.zero_le _ |>.trans_lt hQ
  have h := (hf.periodize hL).divide hQ'
  rw [Nat.div_eq_of_lt hQ] at h
  have he (x : ℂ) :
      periodize L (mesh L Q f) x =
      ∑ j ∈ range Q, periodize L f ((x * Q + j)/Q) := by
    unfold periodize mesh point
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have hQ'' : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ'.ne'
    rw [add_div (x * Q), mul_div_cancel_right₀ _ hQ'']
    ring_nf
  rw [he z, he 0, zero_mul]
  exact h.eq_const (z * Q)

theorem one_le_total {L Q : ℕ} {f : ℂ → ℂ}
    (hf : ∀ x : ℝ, 0 ≤ f x) (h1 : f 0 = 1) (hL : 0 < L) (hQ : 0 < Q) :
    1 ≤ ‖periodize L (mesh L Q f) 0‖ := by
  suffices h : (1:ℂ) ≤ periodize L (mesh L Q f) 0 by
    exact h.1.trans (re_le_norm _)
  unfold periodize mesh
  have h(i j : ℕ) : 0 ≤ f (point L i 0 + j/Q/L) := by
    simpa [point] using hf ((offset L i) / L + j/Q/L)
  refine le_trans ?_ (single_le_sum
    (fun i _ => Finset.sum_nonneg (fun j _ => h i j)) (mem_range.mpr (show L/2 < L by omega)))
  refine le_trans ?_ (single_le_sum (fun j _ => h _ j) (mem_range.mpr hQ))
  simp [point, offset, h1]

structure Window (L n D : ℕ) (C E : ℝ) (w : ℂ → ℂ) : Prop where
  trig : Trig D w
  total (z : ℂ) : periodize L w z = 1
  bound (z : ℂ) (hz : ‖z‖ ≤ 2) (i : ℕ) (hi : i ∈ range L) :
    point L i z ∈ disk ∧
    ‖w (point L i z)‖ * (C * ‖gap (point L i z)‖)^n ≤ E

theorem exists_window (C : ℝ) (hC : 0 < C) :
    ∃ d L₀ : ℕ, ∀ (L n : ℕ), L₀ ≤ L →
    ∃ w, Window L n (d*n) C (((d*n/L+1 : ℕ) : ℝ) * (1/4)^n) w := by
  obtain ⟨m,hm,δ,hδ,h⟩ := cutoff hC
  obtain ⟨L₀,h₀⟩ := exists_nat_gt (2/δ)
  let d := m+m
  refine ⟨d,L₀,fun L n hL => ?_⟩
  have hL' : (0:ℝ) < L := lt_trans (by positivity) (h₀.trans_le (by exact_mod_cast hL))
  have hL'' : 0 < L := by exact_mod_cast hL'
  have hsmall : (2:ℝ)/L ≤ δ := by
    rw [div_le_iff₀ hL', mul_comm, ← div_le_iff₀ hδ]
    exact h₀.le.trans (by exact_mod_cast hL)
  let f (x : ℂ) := fejer m x ^ n
  let Q := d*n/L+1
  let S := periodize L (mesh L Q f) 0
  have hQ : 0 < Q := Nat.succ_pos _
  have hS : 1 ≤ ‖S‖ :=
    one_le_total (fun x => pow_nonneg (fejer_nonneg _ x) _) (by simp [f, fejer_one hm]) hL'' hQ
  have hS' : S ≠ 0 := norm_pos_iff.mp (by linarith)
  have hf : Trig (d*n) f := (fejer_trig _).pow _
  refine ⟨_, (hf.mesh L Q).const_mul S⁻¹, ?_, ?_⟩
  · intro z
    unfold periodize
    simp only [← mul_sum]
    change S⁻¹ * periodize L (mesh L Q f) z = 1
    rw [const_total hf hL'' (Nat.lt_succ_self _)]
    exact inv_mul_cancel₀ hS'
  intro z hz i hi
  let y := point L i z
  let x : ℝ := offset L i / L
  have hx : |x| ≤ 1/2 := by
    rw [show x = _ from rfl, abs_div, abs_of_pos hL', div_le_div_iff₀ hL' (by norm_num),
      one_mul, mul_comm]
    exact_mod_cast two_offset hi
  have hy : ‖y - x‖ ≤ δ := by
    unfold y point x
    push_cast
    rw [add_div, add_sub_cancel_right, norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right hz hL'.le).trans hsmall
  refine ⟨(h x hx y 0 hy (by simpa using hδ.le)).1, ?_⟩
  change ‖S⁻¹ * mesh L Q f y‖ * (C * ‖gap y‖)^n ≤ (Q:ℝ) * (1/4)^n
  rw [norm_mul, norm_inv, mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hS)).trans ?_
  unfold mesh
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ ((1/4)^n) ?_).trans_eq (by simp)
  intro j hj
  unfold f
  rw [norm_pow, ← mul_pow, mul_comm]
  refine pow_le_pow_left₀ (by positivity) (h x hx y _ hy ?_).2 _
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right ?_ hL'.le).trans hsmall
  have : (j:ℝ) < Q := by exact_mod_cast mem_range.mp hj
  rw [div_le_iff₀ (by positivity)]; linarith

/-! ### Averaging theorem -/

open Filter

def average (L : ℕ) (w : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range L, w i z * f (z + offset L i)

/-- A fixed holomorphic partition of unity indexed by `L` centered integer
shifts, giving a periodic approximation operator with bandwidth `K`. -/
structure Averager (L K : ℕ) (E : ℝ) where
  w : ℕ → ℂ → ℂ
  diff (i : ℕ) : Differentiable ℂ (w i)
  total (z : ℂ) : ∑ i ∈ range L, w i z = 1
  approx (B : ℝ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
      (hb : ∀ z, ‖z‖ ≤ L → ‖f z‖ ≤ B) :
    ∃ p, Trig K p ∧ ∀ z : ℂ, ‖z‖ ≤ 2 → ‖average L w f z - p z‖ ≤ B * E

theorem average_eq {L : ℕ} (hL : 0 < L) (w f : ℂ → ℂ) :
    average L (fun i z => w (point L i z)) f =
      periodize L (fun x => w x * f (x * L)) := by
  have h : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext z
  simp [average, periodize, point, h]

theorem decay (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, L ≤ n →
      (L:ℝ) * (((d*n/L+1:ℕ) : ℝ) * (1/4)^n) ≤ Real.exp (-(n:ℝ)/2) := by
  have he : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have ht := (tendsto_self_mul_const_pow_of_lt_one (r := (1/4)*Real.exp (1/2))
    (by positivity) (by linarith)).const_mul ((d+1:ℕ):ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro L hL
  have : L * (d*n/L+1) ≤ (d+1)*n := by
    rw [mul_add, mul_one, add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) hL
  rw [show -(n:ℝ)/2 = -(n*(1/2)) by ring, Real.exp_neg, Real.exp_nat_mul,
      ← one_div, le_div_iff₀ (by positivity),
      ← mul_assoc (L:ℝ), mul_assoc, ← mul_pow]
  rw [← mul_assoc] at hn
  refine le_trans ?_ hn.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)

/-- For precision parameter `n ≥ L`, average over `L` shifts with
periodic approximation error `exp(-n/2)` (relative to the norm on
the large disk), bandwidth `O(n/L)`. -/
theorem averaging :
    ∃ d L₀ : ℕ, ∀ L n : ℕ, L₀ ≤ L → L ≤ n →
    Nonempty (Averager L (d*n/L) (Real.exp (-(n:ℝ)/2))) := by
  obtain ⟨C,hC,hp⟩ := local_approx
  obtain ⟨d,L₀,hw⟩ := exists_window C hC
  obtain ⟨N,hN⟩ := eventually_atTop.1 (decay d)
  refine ⟨d+1,max (max N L₀) 1, fun L n hL hn => ?_⟩
  obtain ⟨w,h⟩ := hw L n (by omega)
  refine ⟨⟨fun i z => w (point L i z), ?_, h.total, ?_⟩⟩
  · exact fun i => h.trig.differentiable.comp (by unfold point; fun_prop)
  intro B f hf hb
  have hb' : Bounded B (fun x => f (x * L)) := by
    refine ⟨by fun_prop, fun x hx => hb _ ?_⟩
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity)
      ((mem_closedBall_zero_iff.mp hx).trans (by norm_num))
  obtain ⟨p,hp',he⟩ := hp n _ _ hb'
  have hl : 0 < L := by omega
  rw [add_mul, one_mul]
  refine ⟨_, (h.trig.mul hp').periodize hl, fun z hz => ?_⟩
  rw [average_eq hl]
  unfold periodize
  rw [← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hN n (by omega) L hn) hb'.nonneg)
  rw [mul_left_comm B]
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (by rw [card_range])
  intro i hi
  rw [← mul_sub, norm_mul]
  obtain ⟨hx, hw'⟩ := h.bound z hz i hi
  refine (mul_le_mul_of_nonneg_left (he _ hx) (norm_nonneg _)).trans ?_
  rw [mul_left_comm _ B]
  exact mul_le_mul_of_nonneg_left hw' hb'.nonneg

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier
