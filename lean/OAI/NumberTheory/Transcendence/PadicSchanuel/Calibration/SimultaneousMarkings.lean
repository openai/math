module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusMarking
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.ArchimedeanReference
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RootsOfUnityOrder
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.LaurentApproximations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.PolynomialFlags

/-!
# Simultaneous root markings at archimedean and finite places

The comparison uses archimedean logarithms with prescribed limiting
values. At a finite place the difference between the two markings records
the Kummer packet digit.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Filter
open scoped Topology

section
variable {p n L : ℕ} [Fact p.Prime] [HasFullValueGroup]

namespace MetricComparison
open Calibration

variable {j : CalibrationProblem p} {f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan} {w : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Waist j.plan}

def ArchimedeanPhases.shot (s : ArchimedeanPhases j f w) (i : f.I) (b : ℕ) : Shot where
  place := .arch (f.σ i () b)
  v := .arch 1
  σ := Sampling.arch j f i b
  map_a := rfl
  map_abv _ := rfl
  normal _ := rfl
  u := s.z i b .u
  y := s.z i b .t

variable {u : LocalPriceExtension p} {s : ArchimedeanPhases j f w}

def PairedEvaluations.shot (c : PairedEvaluations u s) (arc : Bool) (i : f.I) (b : ℕ) : Shot where
  place := c.lamp.place i b
  v := .fin LocalWeights.valuationPlace
  σ := c.lamp.π i b
  map_a := rfl
  map_abv x := u.norm_emb (c.lamp.σ i b) x
  normal h := (zero_ne_one (α := ℝ) h).elim
  u := c.point arc i b .u
  y := c.point arc i b .t

end MetricComparison

namespace Calibration

variable [StateSpace.Facts] {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}

/-- SimultaneousMarking structure.
`shade` offsets analytic → arithmetic, `shift` common arithmetic → arc. -/
structure SimultaneousMarking (A : Preset B) (s : MeasurementStage (P.job d)) (u : LocalPriceExtension p) where
  sprite : Sprite A s
  mark (m : ℕ) : Marks A m (s.rootsOfUnityOrder L m)
  screen : MetricComparison.ArchimedeanPhases (P.job d) s.f s.w
  charge (α : (P.job d).P) : MetricComparison.PairedEvaluations u screen

  logs : Bool → s.f.I → ℕ → ThetaLimit n → ℂ
  drift : ∀ᶠ i in s.f.V, ∀ arc, Tendsto (logs arc i) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud
    (𝓝 ((sprite.torusCenters i).ℓ arc false false))
  χ (i : s.f.I) : (MatrixModels.R L (s.band i))ˣ
  phase : ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, let m := s.f.n i
    s.f.σ i () b (mark m).ζ =
      Polylogarithm.spin (1 / s.rootsOfUnityOrder L m) ^ (χ i : MatrixModels.R L (s.band i)).val
  shade (arc : Bool) (i : s.f.I) : ThetaLimit n → MatrixModels.R L (s.band i)
  shade_x (i j) : shade true i (.x j) = 0
  arch_mark : ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, ∀ arc q, let m := s.f.n i
    (mark m).root arc (screen.shot i b) q =
      Polylogarithm.spin (1 / s.rootsOfUnityOrder L m) ^ (shade arc i q).val * Polylogarithm.spin (logs arc i b q / s.rootsOfUnityOrder L m)

  shift (α : (P.job d).P) (i : s.f.I) : ThetaLimit n → MatrixModels.R L (s.band i)
  shift_support (α i q) (hq : ∀ j, q ≠ .x j) : shift α i q = 0
  loc_mark (α) : ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, ∀ q, let m := s.f.n i
    let S := (charge α).shot true i b
    (mark m).root true S q =
      (S.σ (mark m).ζ) ^ (shift α i q).val * (mark m).root false S q
  short (α) : ∀ᶠ i in s.f.V, ∀ j, let m := s.f.n i
    ((-(shift α i (.x (.inl (P.sel j))))).val : ZMod (L ^ P.m m)) =
      (P.u m : ZMod (L ^ P.m m)) * (MomentPacking.samplePoints _ _ α j : ZMod (L ^ P.m m))
  adapt (α) : ∃ δ : ∀ m, ProductFormula.PadicAlgEquiv p → ThetaLimit n → MatrixModels.R L (s.bits m),
    ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, shift α i = δ (s.f.n i) ((charge α).lamp.σ i b)

  rootsOfUnityOrder : ∀ᶠ m in D.U, P.m m ≤ MatrixModels.depth L (s.bits m)
  budget : ∃ R : ℕ → Places.Place → ℝ, D.clock.Sub (fun m => (P.μ m).toLaw.mean (R m)) ∧
    ∀ᶠ m in D.U, Places.Light (R m) ∧ ∀ v, Envelope A m (s.rootsOfUnityOrder L m) v (R m v) (R m v)
  arch_good : ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, ∀ arc,
    (mark (s.f.n i)).Good arc (screen.shot i b) s.s
  loc_good (α) : ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, ∀ arc a,
    (mark (s.f.n i)).Good arc ((charge α).shot a i b) s.s

end Calibration

end

namespace Calibration

def HasSimultaneousMarkings : Prop :=
  ∀ [HasFullValueGroup] [StateSpace.Facts] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime], L ≠ p →
  ∀ {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
    (A : Preset B) (s : MeasurementStage (P.job d)) (u : LocalPriceExtension p),
    ComplexPoints.AvoidsSmallExceptions s.f → Sampling.HasCoupledSelection u (P.job d) s.f MetricComparison.Key →
    Nonempty (SimultaneousMarking A s u)

end Calibration

end OAI.NumberTheory.Transcendence.PadicSchanuel
