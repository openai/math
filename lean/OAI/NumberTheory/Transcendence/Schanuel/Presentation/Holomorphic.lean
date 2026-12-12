module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
public import OAI.NumberTheory.Transcendence.Schanuel.Subharmonic.Limit
import OAI.Analysis.Harmonic.Convexity
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Plurisubharmonic

/-!
## Holomorphic generators and the GL rule

See MH §B1. Volumes are subharmonic (including a decreasing-limit
presentation); we only need families without rank drop.

We obtain not just the determinant rule but a uniform finite-hub
estimate by following a singular-value geodesic a long way in both
directions. After subtracting the expected log-volume change, our
function is convex (complexification; imaginary directions invisible).
It's nearly bounded for fixed port layout and spectral excursion not too
large compared to the hub distance (by answering from the origin,
cf. `Presentation.VolumeLimit`); hence nearly constant.
-/

public section
noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

open Tensor ThermalPrice Spectrum Filter Topology
open scoped Matrix Classical

variable {X : Type} [Fintype X]

section disk

variable (b : VolumeData) (m : PortLayout) {s : Set ℂ} {M : ℂ → Matrix X m.port ℂ}
  (hs : ∀ z, Surj (M z))
  (hc : ∀ i j, ContinuousOn (fun z => M z i j) s)
  (hd : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) (interior s))

include hc hd

theorem psh_fee (h : ℝ) :
    Subharmonic (fun z => (mk m (M z) (hs z)).fee b h) s := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp only [fee_empty]; exact Subharmonic.const _
  simp only [fee_eq, sub_eq_add_neg]
  apply Subharmonic.add_const
  exact b.price.psh_log _ (f := fun z => vec (M z)) (fun _ => hc _ _) (fun _ => hd _ _)
    (fun z _ => (mk m (M z) (hs z)).vec_ne)

theorem dsh_vol :
    SubharmonicLimit (fun z => (mk m (M z) (hs z)).vol b) s :=
  ⟨_, fun n => psh_fee b m hs hc hd n,
    fun _ _ _ _ h => fee_anti _ _ (Nat.cast_le.mpr h),
    fun _ _ => (tends_fee ..).comp tendsto_natCast_atTop_atTop⟩

theorem dsh_total :
    SubharmonicLimit (fun z => (mk m (M z) (hs z)).total b) s :=
  (dsh_vol b m hs hc hd).nonneg_mul (Nat.cast_nonneg _)

end disk

variable [DecidableEq X]

lemma fee_of_unitary (m : PortLayout) {M N : Matrix X m.port ℂ}
    (hM : Surj M) (hN : Surj N)
    {U : Matrix X X ℂ} (hu : U * Uᴴ = 1) (he : M = U * N) (b : VolumeData) (h : ℝ) :
    (mk m M hM).fee b h = (mk m N hN).fee b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_empty, fee_empty]
  rw [fee_eq, fee_eq]
  apply congrArg (· - _)
  apply congrArg Real.log
  subst M
  exact b.price.iso_left (mul_eq_one_comm.mp hu) _ _ _

lemma vol_of_unitary (m : PortLayout) {M N : Matrix X m.port ℂ}
    (hM : Surj M) (hN : Surj N)
    {U : Matrix X X ℂ} (hu : U * Uᴴ = 1) (he : M = U * N) (b : VolumeData) :
    (mk m M hM).vol b = (mk m N hN).vol b :=
  iInf_congr (fee_of_unitary m hM hN hu he b)

section glide

variable (g : Gen X) (s : LogSVD g.mat)

/-- Unit-row companion. -/
@[expose, implicit_reducible]
def dry : Gen X where
  portLayout := g.portLayout
  mat := s.right
  surj := (LogSVD.iso _ s.right_mul).surjective

private def glideMat (z : ℂ) : Matrix X g.portLayout.port ℂ :=
  Matrix.diagonal (fun i => Complex.exp (z * s.pitch i)) * s.right

private def glideStave (z : ℂ) : LogSVD (glideMat g s z) where
  pitch i := z.re * s.pitch i
  left := Matrix.diagonal (fun i => Complex.exp ((z - z.re) * s.pitch i))
  right := s.right
  right_mul := s.right_mul
  eq_mul := by
    simp only [glideMat, keys, Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul]
    congr 1
    ring
  left_mul := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp]

private def glide (z : ℂ) : Gen X where
  portLayout := g.portLayout
  mat := glideMat g s z
  surj := (glideStave g s z).surjective

private lemma glideMat_real (x : ℝ) :
    glideMat g s x = keys (fun i => x * s.pitch i) * s.right := by
  simp [glideMat, keys]

private lemma glide_zero :
    glide g s (0:ℝ) = dry g s := by
  have he : glideMat g s (0:ℝ) = s.right := by
    rw [glideMat_real]
    simp [keys]
  unfold glide dry
  congr 1

private lemma glide_one (b : VolumeData) (h : ℝ) :
    g.fee b h = (glide g s (1:ℝ)).fee b h := by
  refine fee_of_unitary g.portLayout g.surj (glide g s (1:ℝ)).surj s.left_mul ?_ b h
  change g.mat = s.left * glideMat g s (1:ℝ)
  simpa only [glideMat_real, one_mul, ← Matrix.mul_assoc] using s.eq_mul

private lemma convex_glide (b : VolumeData) (h : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => (glide g s x).fee b h) := by
  apply Subharmonic.convex_real (f := fun z => (glide g s z).fee b h)
  · refine psh_fee b g.portLayout (M := glideMat g s)
      (fun z => (glide g s z).surj) ?_ ?_ h
    all_goals
      intro i j
      simp only [glideMat, Matrix.diagonal_mul]
      fun_prop
  · intro z
    refine fee_of_unitary g.portLayout _ _ (glideStave g s z).left_mul ?_ b h
    rw [glideMat_real, ← Matrix.mul_assoc]
    exact (glideStave g s z).eq_mul

private lemma slope_bounds {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {m C E r : ℝ} (hr : 1 ≤ r)
    (h0 : -C ≤ f 0)
    (hend : ∀ x : ℝ, |x| = r → f x ≤ x * m + E + C) :
    |f 1 - f 0 - m| ≤ (2 * C + E) / r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [abs_le]
  constructor
  · have h1 := hf.slope_mono_adjacent (Set.mem_univ (-r)) (Set.mem_univ 1)
      (neg_neg_of_pos hr0) zero_lt_one
    rw [sub_zero, div_one, zero_sub, neg_neg, div_le_iff₀ hr0] at h1
    rw [← neg_div, div_le_iff₀ hr0]
    linarith [hend (-r) (by rw [abs_neg, abs_of_pos hr0])]
  · have h1 := hf.slope_mono (Set.mem_univ 0) ⟨Set.mem_univ 1, one_ne_zero⟩
      ⟨Set.mem_univ _, hr0.ne'⟩ hr
    rw [slope_def_field, slope_def_field, sub_zero, sub_zero, div_one, le_div_iff₀ hr0] at h1
    rw [le_div_iff₀ hr0]
    linarith [hend r (abs_of_pos hr0)]

theorem glide_bound (b : VolumeData) {K r h : ℝ}
    (hpitch : ∀ i, |b.t * s.pitch i| ≤ K) (hr : 1 ≤ r)
    (hh : 0 ≤ h) (hm : r * K ≤ h + b.t / 2) :
    |g.fee b h - (g.dry s).fee b h - b.t * depth g.mat / Fintype.card X| ≤
      (2 * g.portLayout.foldCost + (r * K)^2 / (h + b.t / 2)) / r := by
  rw [glide_one g s b h, ← glide_zero]
  apply slope_bounds (convex_glide g s b h) hr
  · rw [glide_zero]
    have hl := depth_le_fee (g.dry s) b h
    rw [depth_of_iso (g.dry s).mat s.right_mul, mul_zero, zero_div, zero_sub] at hl
    exact hl
  · intro x hx
    have sp (i) : (glideStave g s x).pitch i = x * s.pitch i := by
      simp [glideStave]
    have hx' (i) : |b.t * (glideStave g s x).pitch i| ≤ r * K := by
      rw [sp, mul_left_comm, abs_mul, ← hx]
      exact mul_le_mul_of_nonneg_left (hpitch i) (abs_nonneg _)
    have ed : depth (glide g s x).mat = x * depth g.mat := by
      change depth (glideMat g s x) = _
      rw [(glideStave g s x).depth_eq, s.depth_eq, Finset.mul_sum]
      simp only [sp]
    have hu := fee_le_depth (glide g s x) b h (glideStave g s x) hx' hh hm
    rw [ed, mul_left_comm, mul_div_assoc] at hu
    exact hu

end glide

/-- Drying estimate, uniform for given port layout and bound on temperature-scaled
pitches. No convergence rate on the *dry* part asserted here. -/
theorem uniform_glide (X : Type) [Fintype X] [DecidableEq X]
    (m : PortLayout) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in atTop, ∀ (b : VolumeData) (g : Gen X), g.portLayout = m →
      ∀ s : LogSVD g.mat, (∀ i, |b.t * s.pitch i| ≤ K) →
      |g.fee b h - (g.dry s).fee b h - b.t * depth g.mat / Fintype.card X| ≤ ε := by
  let r := max 1 ((2 * m.foldCost + 1) / ε)
  have hr : 1 ≤ r := le_max_left ..
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (r * K),
    eventually_ge_atTop ((r*K)^2)] with h hh hm hq b g hg s hp
  have := b.tpos
  apply (glide_bound g s b hp hr hh (by linarith)).trans
  rw [hg, div_le_iff₀ (zero_lt_one.trans_le hr), mul_comm ε]
  have hu : (r*K)^2 / (h + b.t / 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  exact (add_le_add_right hu _).trans ((div_le_iff₀ hε).mp (le_max_right ..))

theorem vol_dry (g : Gen X) (s : LogSVD g.mat) (b : VolumeData) :
    g.vol b = (g.dry s).vol b + b.t * depth g.mat / Fintype.card X := by
  obtain ⟨K, hk⟩ := (Set.finite_range (fun i => |b.t * s.pitch i|)).bddAbove
  rw [← sub_eq_zero, ← abs_eq_zero]
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add, ← sub_sub]
  apply le_of_tendsto
    (((g.tends_fee b).sub ((g.dry s).tends_fee b)).sub_const _).abs
  filter_upwards [uniform_glide X g.portLayout K hε] with h hu
  exact hu b g rfl s (fun i => hk ⟨i,rfl⟩)

theorem total_dry (g : Gen X) (s : LogSVD g.mat) (b : VolumeData) :
    g.total b = (g.dry s).total b + b.t * depth g.mat := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [s.depth_eq, total_empty]
  rw [total, total, vol_dry g s, mul_add, mul_div_cancel₀ _ (by positivity)]

theorem total_push (g : Gen X) (A : Matrix X X ℂ) (h : Surj A) (b : VolumeData) :
    (g.push A h).total b = g.total b + b.t * Real.log ‖A.det‖ := by
  let s := LogSVD.choose _ g.surj
  let t := LogSVD.choose _ (g.push A h).surj
  obtain ⟨R, hR, he⟩ := s.right_change t (A := A) rfl
  have hv : ((g.push A h).dry t).total b = (g.dry s).total b :=
    congrArg ((Fintype.card X : ℝ) * ·)
      (vol_of_unitary g.portLayout _ _ hR he b)
  rw [total_dry _ t, total_dry g s, hv]
  have ed : depth (g.push A h).mat = depth A + depth g.mat :=
    depth_mul_of_surjective (g.push A h).surj
  rw [ed, depth_square A]
  ring

theorem vol_push (g : Gen X) (A : Matrix X X ℂ) (h : Surj A) (b : VolumeData) :
    (g.push A h).vol b = g.vol b + b.t * Real.log ‖A.det‖ / Fintype.card X := by
  rw [vol_eq, vol_eq, total_push, add_div]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen
