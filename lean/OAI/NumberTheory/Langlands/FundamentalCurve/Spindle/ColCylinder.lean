module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumCol
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RenovateCol
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-!
# Column-cylinder change of association
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}


attribute [local instance_reducible] Sheet.col Sheet.tensor Stage.table

lemma leg_af {A B : Ac} (F : AF A B) (c : Col) (X : A) (i) :
    (c.pack (F X)).inc i ≫ₐ (c.af F X).hom = F.map ((c.pack X).inc i) := by
  simp only [Col.af,Pack.iso,Pack.inc_map,IsoA.refl_hom,Mor.aid_seq]
  rfl

lemma leg_right {A : Ac} [Tensor A] (c : Col) (X Z : A) (i) :
    (c.pack (X ⊗ₒ Z)).inc i ≫ₐ (c.af (tRight Z) X).hom = (c.pack X).inc i ▷ₐ Z :=
  leg_af (tRight Z) _ _ _

variable {X Y Z W : C} (c : Col)

private lemma renSquare (s : Sheet S X) (t : Sheet S Z) :
    (seat (s.tensor t) c) ≫ₐ
      (S.table (s.w.pair t.w)).map (c.af (tRight t.E) s.E).hom =
      (c.af (tRight Z) X).hom ≫ₐ ((s.col c).tensor t).inc := by
  refine (c.pack _).ext_out fun i => ?_
  rw [← Mor.seq_assoc _ (c.af (tRight Z) X).hom,leg_right,
    ← Mor.seq_assoc,seat_leg,Mor.seq_assoc]
  simp only [seatBase, Sheet.tensor]
  rw [← AF.map_seq,leg_right,← Mor.seq_assoc ((c.pack X).inc i ▷ₐ Z),tMap_seq_tMap]
  have leg : (c.pack X).inc i ≫ₐ (s.col c).inc =
      s.inc ≫ₐ _ ◁ₐ S.amp.map ((c.pack s.E).inc i) := seat_leg s c i
  rw [leg]
  simp only [Stage.table,AF.seq,tLeft,Stage.join,tInterchange]
  strings [S.amp]

private lemma renov (s : Sheet S X) (t : Sheet S Z) :
    Renovate ((s.col c).tensor t) ((s.tensor t).col c)
      (c.af (tRight Z) X).symm (.refl _) := by
  suffices Renovate ((s.tensor t).col c) ((s.col c).tensor t)
      (c.af (tRight Z) X) (.refl _) from this.symm
  refine ⟨c.af (tRight t.E) s.E,?_⟩
  simp only [pairMove,Ctx.Iso.coh_refl]
  exact renSquare c s t

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

lemma Drum.Good.grooveAF {d : Drum S ι X Y} {e : Drum S κ Z W}
    (h : d.Good) (k : e.Good) :
    Groove ((d.col c).tensor e) ((d.tensor e).col c) (c.af (tRight W) Y).symm
      (Equiv.refl _) (Equiv.refl _) where
  rebill := by
    rintro ⟨i,j⟩
    refine (renov c d.s e.s).recut.rebill (((h.col c).tensor k).cell _) ?_
    change OnRel _ _ (lexCell ((c.grade d.g).cut i) (e.g.cut j))
      ((c.grade (d.tensor e).g).cut (toLex (i,j)))
    rw [copyRel.grade,copyRel.grade]
    exact copyRel.lex (d.g.cut i) (e.g.cut j) c


def colCylinder (W : C) (K : Sb (c.eval Y)) : Sb (c.eval (Y ⊗ₒ W)) :=
  (c.af (tRight W) Y).symm.sub (K.tensor ⊤)

namespace Drum.Good

variable {c} {d : Drum S ι X Y} {e : Drum S κ Z W} (h : d.Good) (k : e.Good)
include h k

lemma reg_colCylinder {K} (a : (d.col c).reg K) :
    ((d.tensor e).col c).reg (colCylinder c W K) :=
  ((h.grooveAF c k).reg _).mpr ((h.col c).reg_cyl k a)

lemma cash_colCylinder {K} (a : (d.col c).reg K) :
    ((d.tensor e).col c).cash (colCylinder c W K) =
      Matrix.fromBlocks (len C W • (d.col c).cash K) 0 0 0 :=
  ((h.grooveAF c k).cash ((h.col c).tensor k) ((h.tensor k).col c)
    ((h.col c).reg_cyl k a)).trans ((h.col c).cash_cyl k a)

lemma call_colCylinder (hw : Nonempty d.s.slot)
    {P : M.Sq d.s.slot} (hp : M.PSD P)
    (hp' : M.PSD (Matrix.fromBlocks P 0 0 (0 : M.Sq e.s.slot)))
    (J) (hJ : CutTilt.Uses J (d.col c).reg) (z) :
    (((d.tensor e).col c).price (Matrix.fromBlocks P 0 0 0)).call
        (J.refMap (colCylinder c W)) z =
      ((d.col c).price P).call J z * len C W := by

  have L := (h.grooveAF c k).link ((h.col c).tensor k) ((h.tensor k).col c)
    (Matrix.fromBlocks P 0 0 0)
  have E := L.call (J.refMap (fun K => K.tensor ⊤)) z
  rw [← CutTilt.refMap_comp] at E
  exact E.trans ((h.col c).call_cyl k hw hp hp' J hJ z)

end Drum.Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
