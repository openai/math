module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Torch
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Reading.ReadsCube
import OAI.NumberTheory.Langlands.Cube.LayerEff

/-!
# Readings of the wider tester
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube Filter

/-! ### Arrows (as in `Arrows`) -/

section
variable {p q : S.PacketL} {x y : MX M p.val.box q.val.box}

theorem arrow_zeroL (hx : S.bookL.Go false p.val q.val x) :
    S.bookL.arrow p q x = 0 ↔ S.Null x := by
  rw [S.bookL.arrow_zero_iff hx]
  rw [goL_iff] at *
  exact ⟨fun h => h.2.1 rfl, fun h => ⟨hx.1,fun _ => h,hx.2.2⟩⟩

theorem arrow_eqL
    (hx : S.bookL.Go false p.val q.val x) (hy : S.bookL.Go false p.val q.val y) :
    S.bookL.arrow p q x = S.bookL.arrow p q y ↔ S.Null (x-y) := by
  rw [←sub_eq_zero, ←map_sub, arrow_zeroL (hx.sub hy)]

/-- All and only germ-equality of authorized matrices. -/
theorem arrow_germL
    (hx : S.bookL.Go false p.val q.val x) (hy : S.bookL.Go false p.val q.val y) :
    S.bookL.arrow p q x = S.bookL.arrow p q y ↔
      ∀ᶠ i in S.U.f, ∀ j k l,
        (S.v.lamp i).eye.map ((x.val i j).at k l).arr =
        (S.v.lamp i).eye.map ((y.val i j).at k l).arr := by
  rw [arrow_eqL hx hy,Null]
  apply eventually_congr
  refine .of_forall fun i => forall_congr' fun j => forall_congr' fun k => forall_congr' fun l => ?_
  conv_rhs => rw [←sub_eq_zero,← Bench.Eye.map_sub]
  rfl

theorem hom_zeroL (h : ¬ p.val.tag.width ≤ q.val.tag.width) (f : p ⟶ q) : f = 0 := by
  let g := S.bookL.rep f
  have i : S.bookL.Go false p.val q.val g := S.bookL.go_rep f
  rw [← S.bookL.arrow_rep f,arrow_zeroL i]
  exact Null.same ((goL_iff.mp i).2.2 h)

end

variable [Serre.Available.{0}]

section
variable {p q r : S.PacketL} (u : Sheet M.N Idle)

abbrev seeL (f : p ⟶ q) :=
  S.see (u * p.val) (u * q.val) ((S.bookL.rep f).wl u.box)

lemma seeL_arrow {x} (h : S.bookL.Go false p.val q.val x) :
    seeL u (S.bookL.arrow p q x) = S.see _ _ (x.wl u.box) := by
  apply see_eq
  rw [← MX.wl_sub]
  exact (((arrow_eqL (S.bookL.go_rep _) h).mp (S.bookL.arrow_rep _))).wl _

lemma seeL_add (f g : p ⟶ q) : seeL u (f+g) = seeL u f + seeL u g := by
  rw [seeL, map_add, MX.wl_add, see_add]

lemma seeL_strict {p q : S.Packet} (f : p ⟶ q) :
    seeL u (S.inclusion.f.map f) = S.arrow u f :=
  seeL_arrow u (goL.mp (S.book.go_rep f))

variable {u}

lemma seeL_id (x : S.Fit (u * p.val)) :
    seeL u (𝟙 p) = 𝟙 _ := by
  rw [← S.bookL.arrow_id,seeL_arrow _ (.id _),MX.wl_id]
  exact see_id x

lemma seeL_comp (f : p ⟶ q) (g : q ⟶ r)
    (x : S.Fit (u*p.val)) (y : S.Fit (u*q.val)) (z : S.Fit (u*r.val)) :
    seeL u (f ≫ g) = seeL u f ≫ seeL u g := by
  rw [S.bookL.comp_eq, seeL_arrow _ (.seq q.ok (S.bookL.go_rep f) (S.bookL.go_rep g)),
    MX.wl_seq]
  exact (see_comp x y z _ _).symm

end

variable {u : Sheet M.N Idle} {D : S.PacketL → Prop}

@[implicit_reducible]
def view (u : Sheet M.N Idle) (D : S.PacketL → Prop)
    (h : ∀ p, D p → S.Fit (u*p.val)) :
    S.testL.Reading S.reader.heart.C where
  dom := D
  eval := {
    obj p := S.reader.obj (u*p.val.val)
    map f := seeL u f
    map_id p := seeL_id (h _ p.ok)
    map_comp {p q r} _ _ := seeL_comp _ _ (h _ p.ok) (h _ q.ok) (h _ r.ok) }
  add := ⟨seeL_add ..⟩

variable {n : ℕ} {X : Vtx n ⥤ S.PacketL}

/-- Board of chosen MX representatives. -/
def displayL (X : Vtx n ⥤ S.PacketL)
    (f : ∀ i j, (e : i ≤ j) → MX M (X.obj i).val.box (X.obj j).val.box) :
    Board M Idle n where
  obj i := (X.obj i).val
  map := f _ _

def RepresentsL (X : Vtx n ⥤ S.PacketL)
    (f : ∀ i j, (e : i ≤ j) → MX M (X.obj i).val.box (X.obj j).val.box) :=
  ∀ i j e, S.bookL.Go false (X.obj i).val (X.obj j).val (f i j e) ∧
    S.bookL.arrow _ _ (f i j e) = X.map (Cube.hom e)

omit [Serre.Available] in
theorem representsL (X : Vtx n ⥤ S.PacketL) : ∃ f, RepresentsL X f :=
  ⟨_,fun _ _ _ => ⟨S.bookL.go_rep _,S.bookL.arrow_rep _⟩⟩

lemma RepresentsL.exact_iff {f} (fok : RepresentsL X f) (h) (d : ∀ i, D (X.obj i)) :
    S.reader.Exact ((displayL X f).wl u) ↔
    cpx.Acyclic (tot ((view u D h).diagram X d)) := by
  rw [acyclic_tot_iff]
  have e : cellEdge ((view u D h).diagram X d) =
      fun i j v => S.reader.map _ _ ((f i j v.le).wl u.box) := by
    funext i j v
    change seeL u (X.map _) = _
    rw [← (fok i j v.le).2]
    exact seeL_arrow u (fok ..).1
  rw [e]; rfl

def PositiveL (S : Stock M) (X : Vtx n ⥤ S.PacketL) :=
  ∀ {m u r}, HasMass S.s m u.box r →
    (∀ i, GlintL S.s m (u * (X.obj i).val)) →
    ∀ D h d, cpx.Acyclic (tot ((view u D h).diagram X d))

lemma RepresentsL.positive {f} (fok : RepresentsL X f)
    (p : S.MarkedPositive (displayL X f)) : S.PositiveL X :=
  fun v g _ _ _ => (fok.exact_iff ..).mp (p v g)

theorem PositiveL.display (p : S.PositiveL X) (b : S.BrightL)
    {f} (fok : RepresentsL X f) :
    S.MarkedPositive (displayL X f) := by
  intro m u r v g
  exact (fok.exact_iff (D := fun x => GlintL S.s m (u * x.val)) (fun _ => b) g).mpr
    (p v g _ _ _)

variable {Y : Board M Idle n}

theorem MarkedPositive.run (p : S.MarkedPositive Y)
    (r : S.bookL.Runs Y) : S.PositiveL r.cube :=
  RepresentsL.positive (f := fun _ _ => Y.map) (fun _ _ _ => ⟨r.go _,rfl⟩) p

theorem basic_of_exact (h)
    (p : ∀ {n} {X : Board M Idle n} (r : S.bookL.Runs X), S.bookL.Tile X →
      (∀ i, D (r.cube.obj i)) → S.reader.Exact (X.wl u)) :
    (view u D h).Basic := by
  rintro _ ⟨_,X,r,t,rfl⟩ d
  rw [Test.Reading.apply_tot]
  exact (RepresentsL.exact_iff (f := fun _ _ => X.map) (X := r.cube)
    (fun _ _ _ => ⟨r.go _,rfl⟩) h _).mp (p r t d)

theorem Torch.basic [FoilLaw] (a : S.Torch) {m r}
    (v : HasMass S.s m u.box r)
    (g : ∀ p : S.PacketL, D p → GlintL S.s m (u * p.val)) :
    (view u D (fun _ h => a.bright (g _ h))).Basic :=
  basic_of_exact _ (fun _ t d => a.tile t v (fun i => g _ (d i)))

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
