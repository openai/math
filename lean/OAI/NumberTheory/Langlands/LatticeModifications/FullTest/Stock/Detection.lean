module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Whenever
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.View
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Augment
import OAI.NumberTheory.Langlands.DG.CpxMatrix
import OAI.NumberTheory.Langlands.DG.EffTri
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Detection and saturation on the wider tester
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube Filter

open cpx

variable {x : Context M Idle}

structure SpotL (S : Stock M) (x : Context M Idle) (p : S.PacketL) : Prop
    extends S.Shown x p.val where
  nn : YearNN S.U (x.sheet * p.val).box

lemma SpotL.glint {p} (d : S.SpotL x p) (a : x.OK S.s) :
    GlintL S.s x.stamp.mark (x.sheet * p.val) :=
  ⟨(boundL p).meter a d.use,d.white,d.nn⟩

lemma spot_iff (a : x.OK S.s) (p : S.Packet) :
    S.SpotL x (wider p) ↔ S.spot x p :=
  ⟨SpotL.toShown,fun d => ⟨d,(glint a d).relax.nn⟩⟩

lemma inside (a : x.OK S.s) (p : S.PacketL) (u : x.Use S.s p.val.box.use)
    (w : Inside S.F (x.sheet.tag.width + p.val.tag.width)) :
    S.SpotL x p :=
  let g := ((boundL p).meter a u).glint w
  ⟨⟨u,g.white⟩,g.nn⟩

variable [Serre.Available.{0}]

/-- Inputs for detection. -/
structure Lights (S : Stock M) : Prop extends S.StageL where
  torch : S.Torch
  detects : S.Detects
  high : S.Surmounts

namespace Lights

variable (k : S.Lights) [FoilLaw]

include k

@[implicit_reducible]
def read (a : x.OK S.s) : S.testL.Reading S.reader.heart.C :=
  view x.sheet (S.SpotL x) (fun _ d => k.torch.bright (d.glint a))

lemma basic (a : x.OK S.s) : (k.read a).Basic :=
  let m := (Meter.ofMarked a.marked).hasMass
  k.torch.basic m.choose_spec (fun _ d => d.glint a)

omit k [Serre.Available] [FoilLaw] in
lemma acyclic_iso {D : Type*} [Category.{0} D] [Preadditive D] [Linear ℚ D]
    {X Y : (cpx D).Obj} (i : X ≅ Y) : Acyclic X ↔ Acyclic Y :=
  ⟨thick_acyclic.toStable.via_iso i,thick_acyclic.toStable.via_iso i.symm⟩

lemma restrict (a : x.OK S.s) (X : S.test.Tw.Obj) :
    S.Reads X x ↔ ¬ (k.read a).Bad (S.inc.obj X) := by
  let R := k.detects.read a
  have ac (d e) : Acyclic (R.apply X d) ↔ Acyclic ((k.read a).apply (S.inc.obj X) e) := by
    refine acyclic_iso (permIso (R.apply X d) ((k.read a).apply (S.inc.obj X) e)
      (Equiv.refl X.idx) (fun _ => rfl) (fun i => Iso.refl (S.image x.sheet (X.cell i))) ?_)
    intro i j
    change 𝟙 _ ≫ seeL x.sheet (S.inclusion.f.map (X.d i j)) = S.arrow x.sheet (X.d i j) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact seeL_strict _ (X.d i j)
  rw [k.detects.reads a]
  exact not_congr ⟨fun ⟨d,n⟩ =>
    ⟨fun i => (spot_iff a _).mpr (d i),fun h => n ((ac ..).mpr h)⟩,
    fun ⟨d,n⟩ => ⟨fun i => (spot_iff a _).mp (d i),fun h => n ((ac ..).mp h)⟩⟩

def Hot (x : Context M Idle) (p : S.PacketL) : Prop :=
  S.SpotL x p ∧ Inside S.F (x.sheet.tag.width + p.val.tag.width)

lemma find (X) (n : ¬ S.test.null X) {L : Set S.PacketL} (fin : L.Finite)
    {W} (w : S.Used W) (z : S.F → ℚ) :
    ∃ x, ∃ a : S.Cheap x, (k.read a.toOK).Bad (S.inc.obj X) ∧ x.Use S.s W ∧
      (∀ i : S.F, z i ≤ x.sheet.tag.width i) ∧
      ∀ p ∈ L, Hot x p := by
  have : ∃ y : S.F → ℚ, z ≤ y ∧ ∀ p ∈ L, ∀ i : S.F, - p.val.tag.width i < y i := by
    induction L,fin using Set.Finite.induction_on with
    | empty => exact ⟨z, le_rfl,fun _ h => h.elim⟩
    | @insert p _ _ _ ih =>
      obtain ⟨y,l,r⟩ := ih
      refine ⟨y ⊔ (fun i => -p.val.tag.width i + 1),l.trans le_sup_left,?_⟩
      rintro q (rfl|h) i
      · exact lt_of_lt_of_le (lt_add_one _) le_sup_right
      · exact (r _ h _).trans_le le_sup_left
  obtain ⟨y,g,r⟩ := this
  obtain ⟨_,u,j⟩ := hold_setL k.ideal L fin
  obtain ⟨x,a,v,h,b⟩ := k.high X n _ (u.used.union w) y
  rw [k.restrict a.toOK,not_not] at b
  refine ⟨x,a,b,v.mono (In.right (s := S.s) _ _),fun i => (g i).trans (h i),fun p e => ?_⟩
  have t : Inside S.F (x.sheet.tag.width + p.val.tag.width) :=
    fun c k => neg_lt_iff_pos_add.mp ((r _ e ⟨c,k⟩).trans_le (h _))
  exact ⟨inside a.toOK p (v.mono ((j _ e).trans (.left _ _))) t,t⟩

lemma reflects (X) (n : S.testL.null (S.inc.obj X)) : S.test.null X := by
  by_contra h
  obtain ⟨_,fin,t⟩ := S.testL.finite_for_reading (D := S.reader.heart.C) _ n
  obtain ⟨x,a,⟨_,b⟩,_,_,d⟩ := k.find X h fin Usage.empty 0
  exact b (t _ (k.basic a.toOK) (fun _ e => (d _ e).1)).choose_spec

omit k [Serre.Available] [FoilLaw] in
lemma promotes (X) (n : S.test.null X) : S.testL.null (S.inc.obj X) :=
  n _ (S.testL.thick_null.comap S.inc.exact) (fun Y v =>
    S.testL.null_of_rel (S.inclusion.preserves Y v))

theorem glyph {p q : S.PacketL} {g : MX M p.val.box q.val.box}
    (legal : S.bookL.Go false p.val q.val g)
    (f : Foil S.U g) (e : p.val.tag.width = q.val.tag.width)
    (a : x.OK S.s)
    (l : S.SpotL x p) (r : S.SpotL x q) :
    Foil S.U (g.wl x.sheet.box) ∧
    IsIso (seeL x.sheet (S.bookL.arrow p q g)) := by
  have h := f.wl (Meter.ofMarked a.marked).clean (a.fresh l.use) (a.fresh r.use)
  refine ⟨h,?_⟩
  rw [seeL_arrow _ legal]
  have t := h.packets k.torch.dock (l.glint a) (r.glint a)
    (congrArg (x.sheet.tag.width + ·) e)
  constructor
  exact t.see (k.torch.bright (l.glint a))

lemma unit (a : x.OK S.s) (u : S.Spur) {p} (d : u.on p)
    (h : S.SpotL x p) (g : S.SpotL x (wider (u.step d))) :
    IsIso (seeL x.sheet (u.den d)) :=
  (k.glyph (q := wider (u.step d)) (u.legal d) (u.foil d) (u.width d).symm a h g).2

variable {X : S.testL.Tw.Obj}

lemma climbs (z : Hoist X) (a : x.OK S.s)
    (l : Cover X (S.SpotL x)) (r : Cover z.loose (S.SpotL x)) :
    (k.read a).Bad X ↔ (k.read a).Bad z.loose := by
  have h i := k.unit a z.u (z.cover i) (l i) (r i)
  have fl i := k.torch.bright ((l i).glint a)
  have fr i := k.torch.bright ((r i).glint a)
  have w : Acyclic ((k.read a).apply X l) ↔ Acyclic ((k.read a).apply z.loose r) := by
    refine acyclic_iso (permIso ((k.read a).apply X l) ((k.read a).apply z.loose r)
      (Equiv.refl X.idx) (fun _ => rfl) (fun i => @asIso _ _ _ _ _ (h i)) ?_)
    intro i j
    change seeL _ _ ≫ seeL _ (z.loose.d i j) = seeL _ (X.d i j) ≫ seeL _ _
    rw [← seeL_comp _ _ (fl i) (fr i) (fr j), ← seeL_comp _ _ (fl i) (fl j) (fr j)]
    exact congrArg (seeL x.sheet) (z.square i j)
  exact ⟨fun ⟨_,n⟩ => ⟨r, n ∘ w.mpr⟩,fun ⟨_,n⟩ => ⟨l, n ∘ w.mp⟩⟩

variable [RoofLaw]

/-- Null complexes covered by a homogeneous context read acyclic, as long
as the context is fresh with respect to a single reserve (chosen beforehand,
itself meeting policy). -/
theorem reserve (X) (n : S.testL.null X) :
    ∃ W, S.Holds W ∧ ∀ y : Context M Idle, ∀ a : y.OK S.s,
      y.Use S.s W → ¬ (k.read a).Bad X := by
  obtain ⟨z⟩ := k.toStageL.hoist X
  obtain ⟨_,u,p,w⟩ := k.detects.resolution z.target
    (k.reflects _ ((z.null_iff k.toStageL).mp n))
  obtain ⟨_,v,l⟩ := hold_set k.ideal _ (Set.finite_range z.target.cell)
  refine ⟨_,Holds.join k.ideal ⟨u,p⟩ v,fun y a r b => ?_⟩
  apply (k.restrict a z.target).mp (w _ a (r.mono (In.left (s := S.s) _ _)))
  have d : Cover X (S.SpotL y) := b.choose
  refine (k.climbs z a d ?_).mp b
  intro i
  refine (spot_iff a (z.target.cell i)).mpr ⟨r.mono ((l _ ⟨i,rfl⟩).trans (.right ..)),?_⟩
  change S.F.White (y.sheet.tag.width + (z.u.step (z.cover i)).val.tag.width)
  rw [z.u.width]
  exact (d i).white

/-- Conversely, if non-null then even cheap contexts taking everything
to strictly positive interiors can tell us that, after any reserve,
above any bound. -/
theorem saturated (X) (n : ¬ S.testL.null X)
    {W} (w : S.Used W) (γ : S.F → ℚ) :
    ∃ x, ∃ a : S.Cheap x, (k.read a.toOK).Bad X ∧ x.Use S.s W ∧
      (∀ i : S.F, γ i ≤ x.sheet.tag.width i) ∧
      Cover X (Hot x) := by
  obtain ⟨z⟩ := k.toStageL.hoist X
  rw [z.null_iff k.toStageL] at n
  obtain ⟨x,a,b,u,l,d⟩ := k.find z.target (n <| promotes _ ·) (Set.finite_range X.cell) w γ
  have e i := d _ ⟨i,rfl⟩
  exact ⟨x,a,(k.climbs z a.toOK (fun i => (e i).1) b.choose).mpr b,u,l,e⟩

end Lights

/-- All positives are killed, not only the generators. -/
theorem PositiveL.null [FoilLaw] [RoofLaw]
    {n} {X : Vtx n ⥤ S.PacketL} (p : S.PositiveL X) (k : S.Lights) :
    S.testL.null (tot X) := by
  by_contra e
  obtain ⟨_,a,⟨d,b⟩,_⟩ := k.saturated _ e Usage.empty 0
  obtain ⟨_,m⟩ := (Meter.ofMarked a.toOK.marked).hasMass
  apply b
  rw [Test.Reading.apply_tot]
  exact p m (fun i => SpotL.glint (d i) a.toOK) _ _ _

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
