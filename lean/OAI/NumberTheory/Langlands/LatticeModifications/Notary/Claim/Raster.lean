module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Dress.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat

/-!
# Detector raster: gallery for one claimant
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim

open Point Terrain _root_.Filter _root_.Topology Supply

variable {I F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}]
  {S : FieldSetup F} {B : Backdrop} {T : I → WireSys B.N}
  {p : Claim S T} {U : UFrame I} {z : I → Badge → ℕ} {A : Badges} {f : Face}

/-- A placement problem on the era of a single lagged claim. `f` is both the
expanded palette and the gallery face. `w` records in particular that *all*
masking workers come from badges **additional** to A. -/
structure Detector (p : Claim S T) (U : UFrame I) (z : I → Badge → ℕ)
    (A : Badges) (f : Face) where
  D : Dress
  w : D.Woven U z A
  face : D.f = f
  count : 2 ≤ D.n
  slots : f.slots = {p.j}
  G : Show S f D

namespace Detector

variable (R : p.Detector U z A f)

def rack : Rack z R.D.hull :=
  ⟨_,_,R.D.splits,R.D.clock z,fun i b h => congrArg zoomMicro (R.w.workers i b h)⟩

abbrev tour : R.rack.Tour S f := fun i => R.G (R.D.clock z i)

abbrev hull := R.D.hull
abbrev job := (p.lease z R.hull).job
abbrev session := p.session z R.hull
abbrev Prize := p.run.Prize U p.limit z R.hull
abbrev Wins := p.run.Wins U p.limit z R.hull
abbrev Conductor := R.rack.Conductor p
abbrev mask (a : R.Conductor) := fun j => (R.rack.reveal a j).cut

variable (δ : p.run.Log → Offset S.n F)

def On : Rack.Booth p f := fun j c =>
  p.fleck.AtBeat j (δ j) (c ⟨p.j,by simp [R.slots]⟩)

abbrev Plays (a : R.Conductor) :=
  R.rack.Plays R.tour U (R.On δ) a p.o.tuner

/-- Detector guarantee for *any* campaign. Nothing arithmetic yet. -/
structure Green (z₀ η : ℝ) : Prop where
  live : p.run.Live U p.limit z R.hull
  pos : 0 < p.u
  lit : ∀ᶠ j in (p.run.during U).f, ∃ c, R.On δ j c
  prize : ∃ x, R.Prize x
  fits : Show.Fits B p.o.tuner R.G z₀
  thin : R.G.Thin
  expose {x a} : R.Prize x → R.Plays δ a →
    R.job.Strong (p.run.during U) p.u (x ⊓ R.mask a) ∧
      R.job.Small (p.run.during U) p.u (x ⊓ R.mask a) η

end Detector

/-- Geometry required *before* solving, independent of requested width.
In particular a native point, first light, and leg beacon. No assumption
of positive aperture credit on the enlarged palette.
-/
structure Focus (p : Claim S T) (U : UFrame I) (f : Face) : Prop where
  ci : U.CI
  pos : 0 < p.u
  slots : f.slots = {p.j}
  works : p.run.Works U
  ordinary : (p.y p.j).Ordinary
  climate : Climate (p.run.during U) f p.run.site p.limit
  fits : Terrain.Fits f p.limit
  native : S.clock.Native p.o.p ((p.y p.j).order false) p.fleck.blot.w
  light : ∃ r, p.fleck.FirstLight (p.run.during U) r
  hub : ∃ b ∈ f, ∀ i, S.clock.speed (p.limit.colors b) (.inl i) = p.fleck.blot.w (.inl i)

/-- Gallery design through any acceptable tailoring, at arbitrarily large widths. -/
def Raster (p : Claim S T) :=
  ∀ {U z A f P} {δ : p.run.Log → Offset S.n F}, p.Focus U f →
    Tendsto δ (p.run.during U).f (𝓝 1) →
    Dress.Tailor U z A f P →
    ∀ (W : ℚ) (z₀ : ℝ) (η : ℝ), 0 < η →
      ∃ R : p.Detector U z A f, W ≤ R.D.W ∧ P R.D ∧ R.Green δ z₀ η

end OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim
