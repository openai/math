module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Soak
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Rectangle
public import OAI.NumberTheory.Langlands.ULPlan.TotalSub
public import OAI.NumberTheory.Langlands.Stock.Inert
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Starlight.Sodium
import OAI.NumberTheory.Langlands.LeesRect
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.WireInk.LeesFree
import OAI.NumberTheory.Langlands.Stock.Step.StepInert

/-!
# Support descent and passage of annual rectangles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open ArithmeticShtukas.Galley ArithmeticShtukas.Camera

variable [Serre.Available.{0}] (e : Echo U f.W)

private abbrev bow (e : Echo U f.W) (m : f.records I) : Bow (f.brine e.step) where
  gear := (f.press m).R
  kit := m.kit
  scale := m.scale

private def paint (s : Slate f U m) : WireInk (bow e m) s.box s.tray where
  annual _ := aid _
  iso_ae := .of_forall fun _ => (IsoA.refl _).hom_isIso

private lemma paint_iso (s : Slate f U m) :
    (paint e s).iso.hom = s.solo.hom := by
  let p := (f.brine e.step).deck
  have k : p.map (f.see U s.full) (f.see U s.full) (paint e s).ink = aid _ := by
    refine Eq.trans ?_ (p.map_aid _)
    apply p.map_congr_ae
    exact .of_forall fun i => f.B.F.map_aid _
  change p.map (f.see U s.full) (f.see U s.full) (paint e s).ink ≫ₐ s.solo.hom = _
  rw [k,Mor.aid_seq]

include e in
lemma clip_exact (hi : f.W.Inert) (s : Slate f U m) (p : Sb (meal U (f.lamp m) s.box))
    (h : ∀ g : Tape (f.press m) s.box s.box, (mealMap U (f.lamp m) g).push p ≤ p) :
    (f.see U).sub (s.clip p) = s.solo.hom.pull p := by
  refine Starlight.develops ?_
  have sup := (paint e s).free p h
  apply (e.step.inert (fun _ => hi)).sub
  rw [← paint_iso e s]
  exact sup

include e in
lemma soaks {Z : Type} [GeneralizedBooleanAlgebra Z] (hi : f.W.Inert)
    {F : Face} {r : Recipe U (f.lamp m) Z} {wide fee}
    (h : r.Good (m.station U F) wide fee) : Soak F r wide := by
  intro w s y mk c hw a z
  exact clip_exact e hi s _ (fun g => h.sends hw a hw a le_rfl (.of_forall fun _ => le_rfl) g z)

private lemma paint_mul {s t : Slate f U m} (v : s.Splits t) :
    s.fuse t = (f.see U).map ((f.via U).mul s.tray t.tray).hom ≫ₐ
      ((paint e s).mul (paint e t) v).iso.hom := by
  let a := v.poses
  rw [a.fuse,Slate.Poses.band,AF.map_seq,Mor.seq_assoc]
  congr 1
  rw [f.hum_pas]
  let w := (paint e s).mul (paint e t) v
  have eq : f.hum U (Bench.Thread.wire a.weave) = f.hum U
      (x := s.tray ⊗ₒ t.tray) (y := a.slate.tray) w.ink := by
    apply (f.setting U).same
    refine .of_forall fun i => ?_
    change f.B.F.map ((f.press m).mult i _ _) = f.B.F.map ((aid _ ⊗ₐ aid _) ≫ₐ (f.press m).mult i _ _)
    simp
  rw [eq]
  rfl

section
omit [Serre.Available]

variable {N K : Ac.{0}} [Tensor N] [Tensor K] {S : Store} (W : Stock K S) {X Y Y' : K}

private lemma cage_ran (d : W.arr Y' Y) :
    W.cage X d.range = (W.A.wr d X).range := by
  rw [← Mor.push_top,Stock.cage,TensorPP.cyl_push,← Stock.cage,W.cage_top,Mor.push_top]

private lemma cell_ran (d : W.arr Y' Y) :
    W.cell X d.range = (W.A.wl X d).range := by
  rw [W.cell_eq,cage_ran,← Mor.range_seq,W.A.wr_braid]
  exact (W.F.iso (tBraid _ _)).hom_epic.range_seq _

private lemma rect_sub [Abel K] (ex : W.F.Exact) (p : Sb X) (q : Sb Y) :
    W.rect (W.F.sub p) (W.F.sub q) = W.F.sub ((tRight Y).sub p ⊔ (tLeft X).sub q) := by
  rw [Stock.rect,ex.sub_sup]
  congr 1
  · rw [AF.sub,cage_ran,W.A.wr_passive]
    exact (ex.sub_range ((tRight Y).map p.incl)).symm
  · rw [AF.sub,cell_ran,W.A.wl_passive]
    exact (ex.sub_range ((tLeft X).map q.incl)).symm

variable (T : TFun N K) {a b : N}

private lemma rect_lift (p : Sb (W.F (T a))) (q : Sb (W.F (T b))) :
    (W.pull T).rect p q =
      (W.F.map (T.mul a b).hom).push (W.rect p q) := by
  rw [Stock.rect,Stock.rect,Mor.push_sup]
  congr 1
  rw [Stock.cell_eq,Stock.cell_eq]
  change (W.F.map (T.map (tBraid b a).hom)).push
    ((W.F.map (T.mul b a).hom).push (W.cage (T a) q)) = _
  rw [← Mor.seq_push,← Mor.seq_push,← AF.map_seq,← AF.map_seq,T.braid]
end

open Slate

abbrev Starlight.vote (f : Starlight) (U : UFrame I) (m : f.records I)
    {a : Batch (f.press m).N} (p : Sides (f.lamp m) a) :
    Sb (meal U (f.lamp m) a) :=
  (plank U (f.lamp m)).totalSub _ p

include e in
theorem fuse_rect {s t : Slate f U m} (v : s.Splits t)
    {p : Sides (f.lamp m) s.box} {q : Sides (f.lamp m) t.box}
    {D : Sb s.full} {E : Sb t.full}
    (X : (f.see U).sub D = s.solo.hom.pull (f.vote U m p))
    (Y : (f.see U).sub E = t.solo.hom.pull (f.vote U m q)) :
    (f.see U).sub ((tRight t.full).sub D ⊔ (tLeft s.full).sub E) =
      (s.fuse t).pull (f.vote U m (rect (f.lamp m) s.box t.box p q)) := by
  erw [paint_mul e v, Mor.seq_pull]
  rw [← paint_iso e s] at X
  rw [← paint_iso e t] at Y
  let w := (paint e s).mul (paint e t) v
  let j := ((f.via U).mul s.tray t.tray)
  have z := (paint e s).rect_vote (paint e t) p q v
  have first : w.iso.hom.pull (f.vote U m (rect _ _ _ p q)) =
      (e.stock.pull (f.via U)).rect (X:=s.tray) (Y:=t.tray)
        ((f.see U).sub D) ((f.see U).sub E) := by
    rw [X,Y]
    exact z
  rw [rect_lift] at first
  have eq := congrArg (e.F.iso j).hom.pull first.symm
  have l := rect_sub e.stock e.scales.exact D E
  have done := (l.symm.trans ((e.F.iso j).hom_monic.pull_push _).symm).trans eq
  exact done

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
