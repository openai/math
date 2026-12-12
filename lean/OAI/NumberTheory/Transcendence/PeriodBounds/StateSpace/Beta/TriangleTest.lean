module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Pricing

/-!
# Triangle test

*Arithmetic estimates* §E.9, on strong convergence, and the intermediate assertion on
a preliminary primitive (before asking for full GL invariance).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

open MetricMesh MeshCosts
open scoped Alphabet

namespace StateSpace

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

structure TriangleTest (B : Form (StateSpace A t ι)) : Prop where
  valid : B.Valid
  symmetry (g : Matrix ι ι ℝ) (hg : |g.det| = 1) : B.MapsTo B (act g)
  mono {T S : Type} [TopologicalSpace T] {p : T → S}
      {ρ : deck p → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ) (γ : deck p) :
    B.MapsTo B (monodromy A t ρ γ)
  realizes {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
      (Ω : Expo p) {ρ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) :
    Ω.J B f = total Ω f
  embedding : Isometry (fun x : StateSpace A t ι => x.val.raw)
  scalar (c : ℝ) (hc : 0 < c) :
    (c • (1 : Matrix ι ι ℝ)).det ≠ 0 ∧
    ∀ g : Matrix ι ι ℝ, g * (c • 1) = (c • 1) * g
  euclidean : Cloth.Smooth (fun (_ : Unit) (_ : ℂ) => 1)
  energy_emb (f : ℂ → StateSpace A t ι) g :
    energy g (fun z => (f z).val.raw) patch = energy g f patch
  triangle {f : ℂ → StateSpace A t ι} {L} (hf : LipschitzOnWith L f patch)
      (g) (hg : Cloth.Smooth (fun _ : Unit => g)) :
    let j n := rho n ∘ f
    let U := hyperfilter ℕ
    (∀ n, LipschitzOnWith L (j n) patch) ∧
    (∀ z ∈ patch, ∀ w : ℕ → ℂ, (∀ n, w n ∈ patch) → Tendsto w U (𝓝 z) →
      UL.Lim (fun n => j n (w n)) (f z).val.raw) ∧
    Tendsto (fun n => energy g (j n) patch) atTop (𝓝 (energy g f patch)) ∧
    Tendsto (fun n => (A.tariff _).total (j n) patch) U (𝓝 (B.total f patch)) ∧
    ∀ b : Bool, Tendsto (fun n => (A.tariff _).faceJ b g (j n)) U (𝓝 (B.faceJ b g f))

end StateSpace

structure TrianglePricing : Prop where
  exists_testimony [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry]
      (t : Therm) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ B : Form (StateSpace A t ι), StateSpace.TriangleTest B

end OAI.NumberTheory.Transcendence.PeriodBounds
