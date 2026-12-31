module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Verdict
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Flotation
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Domain

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open AssayRun OZero PressureRoots Filter

set_option autoImplicit false

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {I : Type}
variable (L : Loupe I) (f : Supply.Face)
variable (T : I → Terrain l y) (t : Terrain l y) (A : Badges)
variable (k : ∀ i, o.Cuts S (L.letters A i))

local notation "r" => Terrain.land T t L.zoom
local notation "c" => Terrain.cap o T t L.zoom A

def finiteHelm (σ : Sampler o.vox l y) : Helm (c) where
  Setting := Badge → ℝ
  long i d h := Long (L.letters A i) d h
  offer i x d w h := σ.sample (T i) (L.letters A i) x d w h

/-- Local credentials from O0 Reader. -/
structure Landfall (b : Bank) : Prop where
  reanchors : Reanchors b (r) A L.f
  stable : ∀ᶠ i in L.f, ∀ x u, Reframe x u →
    (r).cut o.vox ⊤ A i x = (r).cut o.vox ⊤ A i u

/-- Strict anchor predicate: one finite union of MS anchors (tight ones suffice). -/
def atShore (b : Bank)
    (s : {s : Finset (MSAnchor b (r).v0 A) // ∀ a ∈ s, a.Tight})
    (i : I) (x : (r).poses A i) : Prop :=
  ⟨i,x⟩ ∈ regions (r) s.1

/-- Wages truly dual to saturated evaluation systems, crucially at the windows themselves.
With individual pose tests and pressure exhaustion at these widths. -/
structure Slip : Prop where
  verdict : Verdict L f T t A k
  tests (σ : Sampler o.vox l y) : σ.Valid → σ.Tests L.frame T (L.letters A) k
  recession : HighWater L.frame c (beacon c) k ((r).Allows A) ((r).Quay A)
  finite (σ : Sampler o.vox l y) (b) : σ.Valid → Landfall L T t A b →
    HighWater L.frame c (finiteHelm L T t A σ) k ((r).Allows A) (atShore L T t A b)

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
