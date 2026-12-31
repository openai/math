module

public import OAI.NumberTheory.Langlands.LatticeModifications.RasterTone
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Rack.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# Detector guarantee from pressure and surplus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim

open Point Terrain _root_.Filter _root_.Topology Supply

variable {I F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}]
  {S : FieldSetup F} {B : Backdrop} {T : I → WireSys B.N}
  {p : Claim S T} {U : UFrame I} {z : I → Badge → ℕ} {A : Badges} {f : Face}

namespace Detector

variable [Serre.Available.{0}]
  (R : p.Detector U z A f) (δ : p.run.Log → Offset S.n F) (z₀ η : ℝ)

omit [VelocityKit] [Serre.Available] in
lemma clock_tendsto :
    Tendsto (R.D.clock z) U.f (comap Micro.M atTop) :=
  tendsto_comap_iff.mpr (R.w.flight.big _ R.w.fast.1)

theorem plate (k : p.Focus U f)
    (lit : ∀ᶠ j in (p.run.during U).f, ∃ c, R.On δ j c)
    (fits : Show.Fits B p.o.tuner R.G z₀)
    (thin : R.G.Thin)
    (hc : (p.run.cap p.limit z R.hull).Valid (p.run.during U))
    (valid : (R.rack.rest p).Valid (p.run.during U))
    (tier : Rack.Tiered z R.hull p U)
    (paid : Terrain.Paid p.o p.run.site p.limit (p.run.during U) (p.run.zoom z) R.hull)
    (guards : R.rack.Guards R.tour U p.o.tuner (R.On δ))
    (surplus : Rack.Surplus U R.rack R.tour (R.On δ) p.o.tuner η) :
    R.Green δ z₀ η := by
  let := k.ci
  let := (p.run.down U).ci
  have prize : ∃ x, R.Prize x := by
    let c := p.run.cap p.limit z R.hull
    refine paid.upper.exists_valid ?_ (.of_forall c.mass_pos) (.of_forall c.unit_pos)
      ?_ (.of_forall fun _ => rk_nonneg _)
    · exact .of_forall fun i _ _ h => Set.image_mono fun _ hx => Station.Allows.mono hx h
    obtain ⟨m,h⟩ := hc.mass_le
    exact ⟨max m 1, lt_max_of_lt_right one_pos, h.mono fun i hi =>
      hi.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (c.unit_pos i).le)⟩
  refine ⟨k.live R,k.pos,lit,prize,fits,thin,?_⟩
  have gross : R.rack.Gross R.tour U (R.On δ) p.o.tuner η := by
    intro a ha y hy
    let v := Viewport.one (p.run.during U)
    have one : ∀ i, v.width i = 1 := fun _ => rfl
    exact flooded hc v (R.rack.reveal a) one paid prize _ (surplus v hc one a ha) hy
  intro x a win play
  have wispy : R.rack.Thin R.tour U := thin.comp R.clock_tendsto
  exact ⟨(play.safe wispy guards valid k.pos tier win.hits).strong (Lease.positive ..) k.pos,
    (play.lean gross win).small⟩

end Detector

end OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim
