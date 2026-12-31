module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Rays
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.RayCross
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanRMK
import OAI.NumberTheory.Langlands.SU2.PoissonTransform
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Reading the archimedean orbit law

The adjusted normalized kernel at either sign of nonzero time;
probability in measures.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open Set _root_.MeasureTheory Horizon Kernel

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable [AtInfinity D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (F : RealField D G) (c : ℝ → G)

/-- Adjusted normalized kernel. In manuscript notation the phase
is t ↦ c(-t). Only used for t ≠ 0. -/
def hat (t : ℝ) (l : kerTime D) (x y : G) :=
  ray F c l |t| (y⁻¹*x)

/-- Probability solution of the orbit equation. -/
def PotentialMeasure (x : G) (a : SU2 →ₜ* G) (l : kerTime D) (y : G)
    (μ : Measure SU2) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ t : ℝ, t ≠ 0 → ∀ s : SU2,
    hat F c t l (a s * x) y =
      ∫ u, SU2.poisson (Real.exp (-|t|/2)) (u⁻¹*s) ∂μ

/-- Result in a given model of a real slit experiment. -/
structure HatResult [IsTopologicalGroup G] [CompactSpace G]
    (d : UDual G → ℝ) (E : Experiments D) : Prop where
  presents : (F.kernel.twist c).Presents E
  /-- Density used in adjusted presentation of edge laws (`fc:localu:eq18`). -/
  density (s r τ : ℝ) (ne : s - r - τ ≠ 0) (l : kerTime D) (x y : G) :
    F.density (Real.exp s) (Real.exp r)
      (c (Real.log (Real.exp s)) * x) (c (Real.log (Real.exp r)) * y) (addr τ l) =
      min (Real.exp s) (Real.exp τ * Real.exp r) * hat F c (s - r - τ) l (c τ * x) y
  positive {t : ℝ} : t ≠ 0 → ∀ l x y, 0 < hat F c t l x y
  continuousOn : ContinuousOn
    (fun p : ℝ × kerTime D × G × G => hat F c p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.1 ≠ 0}
  descends (t) : t ≠ 0 → ∀ l x y x' y', F.cost x' x 1 = 0 → F.cost y' y 1 = 0 →
    hat F c t l x' y' = hat F c t l x y
  decay (X) (l : kerTime D) {t s : ℝ} (hs : s ≠ 0) (ht : |s| ≤ |t|) :
    row X (fun x => hat F c t l x 1) =
      Real.exp (-d X * (|t|-|s|)) • row X (fun x => hat F c s l x 1)
  /-- Orbit law (`fc:localu:orbit`). -/
  orbit : ∀ x, ∃ (a : SU2 →ₜ* G) (η : kerTime D → G → Measure SU2),
    (∀ g ∈ connectedComponent (1:G), ∀ s, g * a s * g⁻¹ ∈ range a) ∧
    (∃ s, F.cost (a s * x) x 1 ≠ 0) ∧
    (∀ f : SU2 → ℝ, Continuous f →
      Continuous (fun p : kerTime D × G => ∫ u, f u ∂η p.1 p.2)) ∧
    (∀ l y y', F.cost y' y 1 = 0 → η l y' = η l y) ∧
    ∀ l y μ, PotentialMeasure F c x a l y μ ↔ μ = η l y

variable {F c}

private lemma den (ph : Phase c) (law : OrbitLaw F c)
    (s r τ : ℝ) (ne : s - r - τ ≠ 0) (l : kerTime D) (x y : G) :
    F.density (Real.exp s) (Real.exp r) (c s * x) (c r * y) (addr τ l) =
      min (Real.exp s) (Real.exp τ * Real.exp r) * hat F c (s - r - τ) l (c τ * x) y := by
  have m (a : ℝ) z :
      y⁻¹ * c (τ - s) * (c a * z) = y⁻¹ * (c (τ-s+a) * z) := by
    rw [ph.add, mul_assoc, mul_assoc (c _)]
  rw [RealField.density, RealField.offset, Real.log_exp, Real.log_exp, addr,
    ← mul_assoc, ← shift_add, ← tap_gauge _ (y⁻¹ * c (τ - s)), m s, m r,
    sub_add_cancel, ph.central (τ-s+r),inv_mul_cancel_left,
    show τ-s+r = -(s-r-τ) by ring, show r-s+τ = -(s-r-τ) by ring,← Real.exp_add]
  unfold hat
  let g := y⁻¹ * (c τ * x)
  change Real.exp s * ray F c l (-(s-r-τ)) g = _ * ray F c l _ g
  rcases lt_or_gt_of_ne ne with h | h
  · rw [abs_of_neg h,min_eq_left (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_pos h,min_eq_right (Real.exp_le_exp.mpr (by linarith)),
      ray_neg ph,← law.1 _ h,← mul_assoc,← Real.exp_add]
    congr 2; ring

private lemma same (law : OrbitLaw F c) (t : ℝ) (ht : t ≠ 0) (l : kerTime D) (x y x' y' : G)
    (h : F.cost x' x 1 = 0) (k : F.cost y' y 1 = 0) :
    hat F c t l x' y' = hat F c t l x y := by
  have step a b (e : F.cost b a 1 = 0) : a⁻¹*b ∈ aliasSet F := by
    change F.cost _ _ _ = _
    simpa [e] using congrFun (F.gauge a⁻¹ b a) 1
  unfold hat
  have p := abs_pos.mpr ht
  rw [show y'⁻¹*x' = y'⁻¹*x*(x⁻¹*x') by group,
    ray_fixed _ (step _ _ h), law.1 _ p _ (y'⁻¹*x),law.1 _ p _ (y⁻¹*x),
    show (y'⁻¹*x)⁻¹ = (y⁻¹*x)⁻¹ * (y⁻¹*y') by group,ray_fixed _ (step _ _ k)]

/-- Integrand is continuous, hence integrable against any probability. -/
lemma continuous_orbit_integrand (t : ℝ) (ht : t ≠ 0) (s : SU2) :
    Continuous (fun u => SU2.poisson (Real.exp (-|t|/2)) (u⁻¹*s)) :=
  (SU2.continuous_poisson ⟨(Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by linarith [abs_pos.mpr ht])⟩).comp
    (continuous_inv.mul continuous_const)

variable [IsTopologicalGroup G] [CompactSpace G]
variable {d : UDual G → ℝ} {E : Experiments D}

theorem hat_of_orbit (model : Model E F c d) (law : OrbitLaw F c) :
    HatResult F c d E where
  presents := model.good.toPresents
  density s r τ ne l x y := by
    rw [Real.log_exp,Real.log_exp]; exact den model.phase law s r τ ne l x y
  positive h _ _ _ := ray_pos (abs_ne_zero.mpr h) _
  continuousOn p h := (continuous_ray model.phase.continuous continuous_snd.fst
    continuous_fst.abs (continuous_snd.snd.snd.inv.mul continuous_snd.snd.fst)
    (abs_ne_zero.mpr h)).continuousWithinAt
  descends := same law
  decay X _ _ _ hs ht := by
    simp only [hat,inv_one,one_mul]; exact model.decay X (abs_pos.mpr hs) ht
  orbit x := by
    obtain ⟨a,n,norm,moves,cont,moment⟩ := law.2 x
    choose η hp _ repr using fun l y => (n (l,y)).exists_rmk
    have sol l y : PotentialMeasure F c x a l y (η l y) := by
      refine ⟨hp l y,fun t ht s => ?_⟩
      rw [repr l y _ (continuous_orbit_integrand _ ht s)]
      exact (moment l y _).mpr rfl _ (abs_pos.mpr ht) s
    have unique l y μ (h : PotentialMeasure F c x a l y μ) : μ = η l y := by
      have := hp l y
      have := h.1
      have e : probMean μ = n (l,y) := by
        apply (moment ..).mp
        intro t ht s
        have u := h.2 t ht.ne' s
        rw [← expect_probMean μ (continuous_orbit_integrand t ht.ne' s),hat,abs_of_pos ht] at u
        exact u
      apply Measure.ext_of_integral_eq_on_compactlySupported
      intro f
      have cf : Continuous (fun x => f x) := f.continuous
      rw [← expect_probMean μ cf,e,repr l y _ cf]
    refine ⟨a,η,norm,moves,fun f hf => ((Mean.continuous_expect f).comp cont).congr
      (fun p => (repr p.1 p.2 _ hf).symm),fun l y y' k => ?_,fun l y μ =>
      ⟨unique l y μ,fun e => e.symm ▸ sol l y⟩⟩
    refine unique _ _ _ ⟨hp l y',fun t ht s =>
      (same law t ht l _ y _ y' (F.zero _) k).symm.trans ((sol l y').2 _ ht s)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read
