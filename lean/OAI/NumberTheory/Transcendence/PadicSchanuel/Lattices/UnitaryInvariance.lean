module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Convexity
-- For the private convex slope estimate slope_bounds.
import all OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Volume under change of basis

Subtract the expected log-volume change along a path that scales the singular
values. The remaining function is convex and nearly bounded over long
intervals at large evaluation distance. This gives a uniform finite-distance
estimate and the determinant rule for the limiting volume.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

open Tensor ThermalPrice Spectrum Filter Topology
open scoped Matrix Classical

variable {X : Type} [Fintype X]

lemma fee_of_unitaryₚ (m : PortLayout) {M N : Matrix X m.port ℂ}
    (hM : Surj M) (hN : Surj N)
    {U : Matrix X X ℂ} (hu : ValuedOrthonormalRows U) (he : M = U * N) (b : ValuedVolumeData) (h : ℝ) :
    (mk m M hM).feeₚ b h = (mk m N hN).feeₚ b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_emptyₚ, fee_emptyₚ]
  rw [fee_eqₚ, fee_eqₚ]
  apply congrArg (· - _)
  apply congrArg Real.log
  subst M
  exact b.price.iso_left hu.transpose _ _ _

lemma vol_of_unitaryₚ (m : PortLayout) {M N : Matrix X m.port ℂ}
    (hM : Surj M) (hN : Surj N)
    {U : Matrix X X ℂ} (hu : ValuedOrthonormalRows U) (he : M = U * N) (b : ValuedVolumeData) :
    (mk m M hM).volₚ b = (mk m N hN).volₚ b :=
  iInf_congr (fee_of_unitaryₚ m hM hN hu he b)

variable [DecidableEq X]

section scaling

variable (g : Gen X) (s : ValuedSVD g.mat)

/-- Unit-row companion. -/
@[expose, implicit_reducible]
def dryₚ : Gen X where
  portLayout := g.portLayout
  mat := s.right
  surj := (ValuedSVD.iso _ s.right_mul).surjective

private def scaledMatrix (z : ℝ) : Matrix X g.portLayout.port ℂ :=
  keysₚ (fun i => z * s.pitch i) * s.right

private def scaledDecomposition (z : ℝ) : ValuedSVD (scaledMatrix g s z) where
  pitch i := z * s.pitch i
  left := 1
  right := s.right
  right_mul := s.right_mul
  eq_mul := by rw [Matrix.one_mul]; rfl
  left_mul := .one

private def scaledGenerator (z : ℝ) : Gen X where
  portLayout := g.portLayout
  mat := scaledMatrix g s z
  surj := (scaledDecomposition g s z).surjective

private lemma scaledGenerator_zero :
    scaledGenerator g s (0:ℝ) = dryₚ g s := by
  have he : scaledMatrix g s (0:ℝ) = s.right := by
    rw [scaledMatrix]
    simp [keysₚ]
  unfold scaledGenerator dryₚ
  congr 1

private lemma logCost_eq_at_one (b : ValuedVolumeData) (h : ℝ) :
    g.feeₚ b h = (scaledGenerator g s (1:ℝ)).feeₚ b h := by
  refine fee_of_unitaryₚ g.portLayout g.surj (scaledGenerator g s (1:ℝ)).surj s.left_mul ?_ b h
  change g.mat = s.left * scaledMatrix g s (1:ℝ)
  simpa only [scaledMatrix, one_mul, ← Matrix.mul_assoc] using s.eq_mul

private lemma convex_logCost_scaledGenerator (b : ValuedVolumeData) (h : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => (scaledGenerator g s x).feeₚ b h) := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp only [fee_emptyₚ]; exact convexOn_const _ convex_univ
  let L := (Layout.atom (b.hub h) X).prod g.portLayout.bank
  let d r i := HasFullValueGroup.exp (r * s.pitch i)
  have k := b.price.log_diag_convex (show L.At (b.hub h) Prod.fst from
    (fun _ _ h => h.1 rfl)) (vec s.right) s.pitch d (fun _ _ => HasFullValueGroup.ν_exp _)
  have e x : (scaledGenerator g s x).feeₚ b h =
      b.price.log L (fun i => d x i.1 * vec s.right i) - h * Real.log (Fintype.card X) := by
    rw [fee_eqₚ]
    change b.price.log L (vec (scaledMatrix g s x)) - _ = _
    congr 2
    funext i
    simp [d, vec, scaledMatrix, keysₚ]
  simp only [e]
  exact k.sub (concaveOn_const _ convex_univ)

theorem normalization_bound (b : ValuedVolumeData) {K r h : ℝ}
    (hpitch : ∀ i, |b.t * s.pitch i| ≤ K) (hr : 1 ≤ r)
    (h_pos : 0 < h) (hm : r * K ≤ h) :
    |g.feeₚ b h - (g.dryₚ s).feeₚ b h - b.t * depthₚ g.mat / Fintype.card X| ≤
      (2 * g.portLayout.foldCost + (r * K)^2 / h) / r := by
  rw [logCost_eq_at_one g s b h, ← scaledGenerator_zero]
  apply slope_bounds (convex_logCost_scaledGenerator g s b h) hr
  · rw [scaledGenerator_zero]
    have hl := depth_le_feeₚ (g.dryₚ s) b h
    rw [depth_of_isoₚ (g.dryₚ s).mat s.right_mul, mul_zero, zero_div, zero_sub] at hl
    exact hl
  · intro x hx
    have sp (i) : (scaledDecomposition g s x).pitch i = x * s.pitch i := by
      simp [scaledDecomposition]
    have hx' (i) : |b.t * (scaledDecomposition g s x).pitch i| ≤ r * K := by
      rw [sp, mul_left_comm, abs_mul, ← hx]
      exact mul_le_mul_of_nonneg_left (hpitch i) (abs_nonneg _)
    have ed : depthₚ (scaledGenerator g s x).mat = x * depthₚ g.mat := by
      change depthₚ (scaledMatrix g s x) = _
      rw [(scaledDecomposition g s x).depth_eq, s.depth_eq, Finset.mul_sum]
      simp only [sp]
    have hu := fee_le_depthₚ (scaledGenerator g s x) b h (scaledDecomposition g s x) hx' h_pos hm
    rw [ed, mul_left_comm, mul_div_assoc] at hu
    exact hu

end scaling

/-- The finite-distance cost difference after normalizing the rows converges
to the scaled log singular value sum, uniformly at fixed port layout and
with bounded temperature-scaled log singular values. -/
theorem uniform_normalization_bound (X : Type) [Fintype X] [DecidableEq X]
    (m : PortLayout) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in atTop, ∀ (b : ValuedVolumeData) (g : Gen X), g.portLayout = m →
      ∀ s : ValuedSVD g.mat, (∀ i, |b.t * s.pitch i| ≤ K) →
      |g.feeₚ b h - (g.dryₚ s).feeₚ b h - b.t * depthₚ g.mat / Fintype.card X| ≤ ε := by
  let r := max 1 ((2 * m.foldCost + 1) / ε)
  have hr : 1 ≤ r := le_max_left ..
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (r * K),
    eventually_ge_atTop ((r*K)^2)] with h h_pos hm hq b g hg s hp
  apply (normalization_bound g s b hp hr h_pos hm).trans
  rw [hg, div_le_iff₀ (zero_lt_one.trans_le hr), mul_comm ε]
  have hu : (r*K)^2 / h ≤ 1 :=
    (div_le_one h_pos).mpr hq
  exact (add_le_add_right hu _).trans ((div_le_iff₀ hε).mp (le_max_right ..))

theorem vol_dryₚ (g : Gen X) (s : ValuedSVD g.mat) (b : ValuedVolumeData) :
    g.volₚ b = (g.dryₚ s).volₚ b + b.t * depthₚ g.mat / Fintype.card X := by
  obtain ⟨K, hk⟩ := (Set.finite_range (fun i => |b.t * s.pitch i|)).bddAbove
  rw [← sub_eq_zero, ← abs_eq_zero]
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add, ← sub_sub]
  apply le_of_tendsto
    (((g.tends_feeₚ b).sub ((g.dryₚ s).tends_feeₚ b)).sub_const _).abs
  filter_upwards [uniform_normalization_bound X g.portLayout K hε] with h hu
  exact hu b g rfl s (fun i => hk ⟨i,rfl⟩)

theorem total_dryₚ (g : Gen X) (s : ValuedSVD g.mat) (b : ValuedVolumeData) :
    g.totalₚ b = (g.dryₚ s).totalₚ b + b.t * depthₚ g.mat := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [s.depth_eq, total_emptyₚ]
  rw [totalₚ, totalₚ, vol_dryₚ g s, mul_add, mul_div_cancel₀ _ (by positivity)]

theorem total_pushₚ (g : Gen X) (A : Matrix X X ℂ) (h : Surj A) (b : ValuedVolumeData) :
    (g.push A h).totalₚ b = g.totalₚ b + b.t * Real.log (ν A.det) := by
  let s := ValuedSVD.choose _ g.surj
  let t := ValuedSVD.choose _ (g.push A h).surj
  obtain ⟨R, hR, he⟩ := s.right_change t (A := A) rfl
  have hv : ((g.push A h).dryₚ t).totalₚ b = (g.dryₚ s).totalₚ b :=
    congrArg ((Fintype.card X : ℝ) * ·)
      (vol_of_unitaryₚ g.portLayout _ _ hR he b)
  rw [total_dryₚ _ t, total_dryₚ g s, hv]
  have ed : depthₚ (g.push A h).mat = depthₚ A + depthₚ g.mat :=
    depth_mulₚ h g.surj
  rw [ed, depth_squareₚ A]
  ring

theorem vol_pushₚ (g : Gen X) (A : Matrix X X ℂ) (h : Surj A) (b : ValuedVolumeData) :
    (g.push A h).volₚ b = g.volₚ b + b.t * Real.log (ν A.det) / Fintype.card X := by
  rw [vol_eqₚ, vol_eqₚ, total_pushₚ, add_div]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen
