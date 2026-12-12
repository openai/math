module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameRule

/-!
# Realizing ordinary path systems

The comparison and Galois matrices, in the same frames. In particular
gives a way to lift to full geometric systems.
-/

public section
namespace OAI.NumberTheory.Transcendence.Curves

open AlgebraicGeometry Matrix Groups MumfordTate Arith.Local

class PathRealization : Prop where
  witness {K : IntermediateField ℚ ℂ} [NumberField K]
      {A : Type} [CommRing A] [Algebra K A] [SmoothCurve K A]
      {α : Type} [Finite α] [DecidableEq α]
      (F : PathFrame K A α) (j : ℕ) :
    ∃ (X : Cell (SchFT K)) (r : X.Frames (algebraMap K ℂ) 0 (Word α j)),
      glDual r.period = (F.vertex j).P ∧
      ∀ (p : Nat.Primes) (σ : GK K),
        GeneralLinearGroup.map (stdEmb p) (glDual (X.etTrans p σ r.b r.b)) =
          (F.vertex j).galC p σ

lemma PathFrame.realized [PathRealization] {K : IntermediateField ℚ ℂ} [NumberField K]
    {A : Type} [CommRing A] [Algebra K A] [SmoothCurve K A]
    {α : Type} [Finite α] [DecidableEq α]
    (F : PathFrame K A α) (j : ℕ)
    (R : FrameRule K (RI K))
    (geo : RSys.Pred K (RI K)) (hc : geo.TensorClosed)
    (hr : ∀ (X : Cell (SchFT K)) (r : X.Frames (algebraMap K ℂ) 0 (Word α j)),
      geo (R.obj r) ∧
        ∀ (p : Nat.Primes) (σ : GK K),
          (R.obj r).rho p σ = GeneralLinearGroup.map (stdEmb p) (X.etTrans p σ r.b r.b)) :
    ∃ Y : Sys K (Word α j), geo Y ∧
      ∀ S : Set Nat.Primes,
        Y.restrict qbar (fun z : ↥S × ↥(GK K) => .et z.1.1 z.2) = F.sys j S := by
  obtain ⟨X,r,hP,hT⟩ := PathRealization.witness F j
  refine ⟨(R.obj r).dual,hc.dual (hr X r).1,fun S => RSys.ext hP ?_⟩
  ext1 z
  change glDual ((R.obj r).rho z.1.1 z.2) = _
  rw [(hr X r).2, ← map_glDual]
  exact hT ..

end OAI.NumberTheory.Transcendence.Curves
