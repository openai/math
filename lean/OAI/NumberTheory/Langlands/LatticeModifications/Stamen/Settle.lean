module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Capture
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Paid.Desk

/-! Settlement computation at a raw gauge slot -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Cuisine PIT Folio DG Bench _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

private lemma recovers {C : Ac} [Abel C] {a b c d e f : C}
    {r : Mor b d} {K : Sb e} {β : Mor e f} (u : Mor a b) (s : Mor b c) (m : Mor c d)
    (z : Mor d e) (k : β.ker = K) (r' : r = s ≫ₐ m) :
    (u ≫ₐ s).pull ((m ≫ₐ z) ≫ₐ β).ker = (u ≫ₐ r ≫ₐ z).pull K := by
  rw [Mor.ker_seq,k,← Mor.seq_pull,r',Mor.seq_assoc,Mor.seq_assoc]

variable [Serre.Available.{0}] {I D ι : Type} [AddCommGroup D]
    {M : Machine I} {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}

variable [Db.Law] [BUP.Law] [F.U.CI] {q : Lamps M}
    {h : Hearth F.U q} {l : F.Liner h.setting} {w : h.setting.Watts}
    {r : (l.glass L m).Ready}
    {e : Performance (F.venue L m).C F.thread}
    {c : (l.wind w r).Cue e.action}

variable {Y : Batch M.N} (hy : Fits F.U q Y)
    (v : F.seeds.Obj) (p : F.Token) (live : F.roll.live v p)

def cubePath (l : F.Liner h.setting) (live : F.roll.live v p) :
    Mor (l.view (F.roll.obj (F.plus v (wick h hy)) p))
        (meal F.U q ((F.box v p).mul Y)) :=
  l.row (F.plus v (wick h hy)) p live ≫ₐ
    (peek h (h.setting.ok (l.wire (F.plus v (wick h hy)) p live))).inv ≫ₐ cubemap h hy v p

lemma settles_paid
    {z : F.V L m} {f : Mor (e.action (F.X L m v) (wick h hy)) z}
    {K : Sb (meal F.U q ((F.box v p).mul Y))}
    {u} {β : Mor _ u} (k : β.ker = K)
    (b : Paid r (v := F.plus v (wick h hy)) live (c.sit v (wick h hy)).hom f
      (cubePath hy v p l live ≫ₐ β)) :
    Settles hy v p live c K f := by
  let v' := F.plus v (wick h hy)
  have hd : Fits F.U q (F.box v' p) := h.setting.ok (l.wire v' p live)
  have row : (l.wind w r).row v' p live =
      (r.snap v' p live).hom ≫ₐ l.row v' p live :=
    congrArg ((r.snap v' p live).hom ≫ₐ ·) (Mor.seq_aid (l.row v' p live))
  exact ⟨hd,b.kernel.trans (recovers _ _ _ ((peek h hd).inv ≫ₐ cubemap h hy v p) k row)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
