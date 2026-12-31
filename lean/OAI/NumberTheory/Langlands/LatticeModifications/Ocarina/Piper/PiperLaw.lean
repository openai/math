module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Piper
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Engrave
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Motor.MotorLaw
public import OAI.NumberTheory.Langlands.StorageCountable
import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Trill

/-! # Sound annual actions -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Piper

open PIT Law Filter
open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {B : Bench} {p : Lamp B} {k : AF N B.N} (g : Piper p k)

public theorem motor_real [TensorMeasured N] [RankGenerationAPI] [ModelAPI] [PortCriterion] :
    g.motor.t.IsRealizable := by
  refine engrave p.eval _ (fun a => ⟨_,g.motor.scales a⟩) g.roof ?_ ?_
  · exact fun X a => ⟨_,⟨(g.w.m.move X (k a)).symm⟩⟩
  · intro X n f
    have h := g.rote n f
    simp only [Active.trial_rk _ g.zoom] at h
    exact h

public theorem short_real [TensorMeasured N] [AllLengths N]
    [RankGenerationAPI] [ModelAPI] [PortCriterion] : g.motor.short.IsRealizable :=
  g.motor.short_real g.motor_real

public theorem short_vibration (a b) (h : len N a = len N b) :
    ∃ z : B.S.Region → ∀ X, IsoA (g.motor.short X a) (g.motor.short X b),
      ∀ {X Y} (f : Mor X Y), ∀ᶠ t in B.S.tails,
        (g.motor.short.right a).map f ≫ₐ (z t Y).hom =
          (z t X).hom ≫ₐ (g.motor.short.right b).map f := by
  obtain ⟨i⟩ := (B.iso_iff (k a) (k b)).mpr (by rwa [g.weight,g.weight])
  obtain ⟨z,hz⟩ := vibrate p.eye.store g.zoom g.roof (p.eye.view.iso i)
  refine ⟨fun t X => p.film.clear.liftIso (z t (p.film.incl X)),?_⟩
  intro X Y f
  change ∀ᶠ t in _, (g.motor.t.right a).map (p.film.incl.map f) ≫ₐ
    (z t _).hom = (z t _).hom ≫ₐ (g.motor.t.right b).map (p.film.incl.map f)
  simp only [g.motor_map]
  exact hz _

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Piper
