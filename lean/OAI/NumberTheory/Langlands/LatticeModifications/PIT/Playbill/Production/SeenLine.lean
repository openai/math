module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.CastLine
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus

/-!
# Studio sightlines cast on a calibrated ruler
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open _root_.CategoryTheory Probe DG

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {B : Playbill M D ι} [CastLaw] [CanvasLaw] {σ : Type} [Fintype σ] {d : σ → ℕ}
    {L : Lab ι} {b : ℕ} {s : Lab.Stencil σ ι}
    {t : Ruler M D (Line ℚ d)}

lemma Production.castLine (h : B.Production L b) {m : Seal.Mode}
    {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart} {r} (y : Y.Good r)
    (x : B.studio.Sightline L m Y)
    (k : t.Calibrated B.edict s) (p : Line ℚ d) :
    ((B.scene L).bedplate m).CastLine s p
      (((Abacus.mk B.stamp t).roll B).post Y.up)
      (B.studio.seen L m Y (k.pencil.f.obj p)) r
      (fun i u => x.iso i (k.pencil.f.obj p) u) := by
  let a := (h.toStocked.cast.abacus k.toRuns).post Y.up
  refine ⟨_, h.valid.shines m y k.pencil, (x.frame k.pencil).usingMatch a,
    B.studio.lampTrace L m Y k.pencil p, fun i u => ?_⟩
  erw [Light.Frame.usingMatch_iso]
  change _ ≪≫ Y.up.mapIso (Iso.refl _) = _
  erw [Functor.mapIso_refl, Iso.trans_refl, Studio.Sightline.frame_iso]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
