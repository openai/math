module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock.Fee
import OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Bridge.Cross
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Images across a shift or a twisted cylinder
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope
variable {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith}
  {X Y H : C} {m : ℝ} {P : S.Paint R} {P' : S'.Paint R'}
  {s : Stock P H} {s' : Stock P' H}

theorem carried (l : s.Law m) (l' : s'.Law m)
    (f : AddMap R R') (h : s.Hinge s' f.c)
    {A : R.Bundle} {B : R'.Bundle}
    {e : Mor A.gen (P.bundle X).gen} {g : Mor B.gen (P'.bundle Y).gen}
    (r : A.Rat (P.bundle X) e) (r' : B.Rat (P'.bundle Y) g)
    (i : IsoA (f.bundle A).obj B.obj)
    (w : IsoA (f.c (wb P X)) (wb P' Y))
    (eq : (f.bundle A).map B i.hom ≫ₐ g = f.g.map e ≫ₐ
      (f.bundle (P.bundle X)).map (P'.bundle Y) w.hom) :
    s'.image B g = h.carry w (s.expose A e).range := by
  unfold image Hinge.carry
  rw [h.b.eval_pull f l'.toLaw h.exact (l.eval r) (l'.eval r') r i w eq]
  erw [(h.follow w).hom_epic.push_pull]

theorem image_join (l : s.Law m) (l' : s'.Law m)
    {j : S.Shift S'} {b : BasedTMap P.F P'.F} (k : s.Joins s' j b)
    {A : R.Bundle}
    {e : Mor A.gen (P.bundle X).gen}
    (r : A.Rat (P.bundle X) e)
    (r' : (b.bundle A).Rat (P'.bundle X) (b.g.map e ≫ₐ (b.giso X).hom)) :
    s'.image (b.bundle A) (b.g.map e ≫ₐ (b.giso X).hom) = j.cut (s.image A e) := by
  obtain ⟨h,c⟩ := k
  refine (carried l l' _ h r r' (.refl _) (b.ciso X) ?_).trans (c _)
  rw [show (IsoA.refl _).hom = aid _ from rfl, Bundle.map_aid, Mor.aid_seq]
  rfl

variable {Z : C}

theorem image_turn (l : s.Law m)
    {A B : R.B} {e : Mor (R.gen A) (P.bundle X).gen} {g : Mor (R.gen B) (P.bundle Z).gen}
    (r : Bundle.Rat A (P.bundle X) e) (r' : Bundle.Rat B (P.bundle Z) g)
    (i : IsoA B (A ⊗ₒ P.F Y)) (j : IsoA Z (X ⊗ₒ Y))
    (eq : g ≫ₐ P.scope.F.map j.hom =
      R.gen.map i.hom ≫ₐ e ⊗ₐ aid _ ≫ₐ (P.scope.F.mul X Y).hom) :
    s.image B g =
      S.sys.pre (H ◁ₐ j.hom) (S.sys.ten.cyl12 Y (s.image A e)) := by
  obtain ⟨h,c⟩ := l.cyl Y
  let f := (P.bundle Y).tensorRight
  let t := (wb P).mul X Y
  let w := t.trans ((wb P).iso j.symm)
  refine (carried l l f h r r' (R.obj.iso i.symm) w ?_).trans ?_
  · have a : (f.bundle A).map B (R.obj.iso i.symm).hom = R.gen.map i.inv := by
      unfold f Bundle.map
      erw [tensorRight_iso]
      rfl
    have v : w.hom = R.obj.map ((P.F.mul X Y).hom ≫ₐ P.F.map j.inv) := by
      change (aid _ ≫ₐ _) ≫ₐ _ = _
      rw [Mor.aid_seq, R.obj.map_seq]
      rfl
    have b : (f.bundle (P.bundle X)).map (P.bundle Z) w.hom =
        (P.scope.F.mul X Y).hom ≫ₐ P.scope.F.map j.inv := by
      rw [v]
      unfold f Bundle.map
      rw [tensorRight_iso]
      change R.gen.map ((P.F.mul X Y).hom ≫ₐ P.F.map j.inv) = (aid _ ≫ₐ _) ≫ₐ _
      rw [Mor.aid_seq, R.gen.map_seq]
      rfl
    rw [a,b]
    have q : g = (g ≫ₐ P.scope.F.map j.hom) ≫ₐ P.scope.F.map j.inv := by
      erw [Mor.seq_assoc, ← P.scope.F.map_seq, j.hom_inv, AF.map_aid, Mor.seq_aid]
    erw [q, eq, Mor.seq_assoc (R.gen.map i.hom),
      ← Mor.seq_assoc (R.gen.map i.inv) (R.gen.map i.hom),
      ← R.gen.map_seq i.inv i.hom, i.inv_hom, R.gen.map_aid,
      Mor.aid_seq, Mor.seq_assoc]
    rfl
  · unfold image
    rw [← c]
    have e : (h.follow t).hom = (h.follow w).hom ≫ₐ s.high.map j.hom := by
      change _ = (_ ≫ₐ s.D.high.map (t.hom ≫ₐ (wb P).map j.inv)) ≫ₐ _
      erw [Mor.seq_assoc, ← s.D.high.map_seq, Mor.seq_assoc, ← (wb P).map_seq,
        j.inv_hom, AF.map_aid, Mor.seq_aid]
      rfl
    unfold Hinge.carry
    erw [← l.pre, e, Mor.seq_push (h.follow w).hom (s.high.map j.hom), (s.high.iso j).hom_monic.pull_push]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock
