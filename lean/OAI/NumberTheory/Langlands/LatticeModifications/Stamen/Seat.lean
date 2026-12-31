module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.CubeStep
public import OAI.NumberTheory.Langlands.LatticeModifications.Wind
import OAI.NumberTheory.Langlands.AcReassociation

/-! Loaded seat at the gauge -/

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

abbrev cubemap
    (h : Hearth F.U q) (hy : Fits F.U q Y) (v : F.seeds.Obj) (p : F.Token) :
    Mor (meal F.U q (F.box (F.plus v (wick h hy)) p))
        (meal F.U q ((F.box v p).mul Y)) :=
  mealMap F.U q (Cache.Freight.cube true Y F.stamp.batch v.1.1 p.val.box)

variable (w r)

private lemma roll :
    ((l.wind w r).step v (wick h hy) p live).hom =
      (l.bound.rollout v (wick h hy) p live).hom := by
  exact Mor.aid_seq (l.bound.rollout v (wick h hy) p live).hom

private lemma path_step
    (hx : Fits F.U q (F.box v p))
    (hz : Fits F.U q ((F.box v p).mul Y))
    (hd : Fits F.U q (F.box (F.plus v (wick h hy)) p)) :
    (l.wind w r).c.F.map ((l.wind w r).step v (wick h hy) p live).hom ≫ₐ
      (peek h hd).inv ≫ₐ cubemap h hy v p =
      fuse h hx hy hz := by
  rw [roll]
  exact cube_step h F.stamp.batch v.1.1 p.val.box Y hx hy hz hd
    (l.bound.rollout v (wick h hy) p live).hom (fun _ => rfl)

variable {w r}

lemma seat (play : c.Plays)
    (hx : Fits F.U q (F.box v p))
    (hz : Fits F.U q ((F.box v p).mul Y))
    (hd : Fits F.U q (F.box (F.plus v (wick h hy)) p)) :
    needle (c.mod p) (c.sit v (wick h hy)).hom ≫ₐ
      (l.wind w r).row (F.plus v (wick h hy)) p live ≫ₐ
      (peek h hd).inv ≫ₐ cubemap h hy v p =
    (w.stage.right (wick h hy)).map ((l.wind w r).row v p live) ≫ₐ
      path h hx hy hz w := by
  erw [needle, Mor.seq_assoc, raₐ% play.seat, Prompt.Cue.grow, path_step _ _ _ _ _ _ hx hz hd]
  erw [Mor.seq_assoc,IsoA.hom_inv_seq,Mor.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
