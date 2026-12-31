module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Warm
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Interval

/-! Capture of gate kernel by a lease -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Cuisine PIT Folio DG Bench _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I D ι : Type} [AddCommGroup D]
    {M : Machine I} {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}

variable [Db.Law] [BUP.Law] [F.U.CI] {q : Lamps M}
    {h : Hearth F.U q} {l : F.Liner h.setting} {w : h.setting.Watts}
    {r : (l.glass L m).Ready}
    {e : Performance (F.venue L m).C F.thread}
    {c : (l.wind w r).Cue e.action}

variable {Y : Batch M.N} (hy : Fits F.U q Y)
    (v : F.seeds.Obj) (p : F.Token) (live : F.roll.live v p)

private lemma row_iso (b : l.Bare) :
    ((l.wind w r).row v p live).IsIso := by
  unfold Prompt.row
  refine (IsoA.hom_isIso _).seq ((b.iso v p live).seq (IsoA.hom_isIso _))

variable {z : F.V L m}
    {f : Mor (e.action (F.X L m v) (wick h hy)) z}

/-- Holds when the gate arrow, seen through the gauge and reduced
using the actor cue, has precisely the paid kernel. -/
def Settles (live : F.roll.live v p) (c : (l.wind w r).Cue e.action)
    (K : Sb (meal F.U q ((F.box v p).mul Y)))
    (f : Mor (e.action (F.X L m v) (wick h hy)) z) : Prop :=
  ∃ hd : Fits F.U q (F.box (F.plus v (wick h hy)) p),
    (((l.wind w r).Γ p).map f).ker =
    (((l.wind w r).Γ p).map (c.sit v (wick h hy)).hom ≫ₐ
      (l.wind w r).row (F.plus v (wick h hy)) p live ≫ₐ
      (peek h hd).inv ≫ₐ cubemap h hy v p).pull K

variable {hy v p live}

lemma capture (b : l.Bare) (play : c.Plays)
    {K : Sb (meal F.U q ((F.box v p).mul Y))}
    (eq : Settles hy v p live c K f) {t : Scalar h.setting.E}
    {bulb : Sweep.Bulb (wick h hy)} {δ : ℝ}
    (hot : Warm w bulb δ t _ K) :
    Pierces (c.mod p) bulb f δ (t.app _).range := by
  obtain ⟨hx,hz,light⟩ := hot
  have i := row_iso (w := w) (r := r) v p live b
  refine light.back i.monic (fun a => (w.stage_scales a).exact) (interval_push t i.epic) ?_
  obtain ⟨hd,ker⟩ := eq
  erw [← Mor.seq_pull, ← seat hy v p live play hx hz hd,
    needle, Mor.seq_assoc, Mor.seq_pull, ← ker, ← Mor.ker_seq]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
