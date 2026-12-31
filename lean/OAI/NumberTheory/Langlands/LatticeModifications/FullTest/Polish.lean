module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Goldwork
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.GildOps
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Rib
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Taut

/-!
# Mixed packets and annual-homogeneous packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube

section
variable [Serre.Available.{0}] [FoilLaw] {p q : S.Packet} {f : MX M p.val.box q.val.box}

lemma Detects.glimpse (h : S.Detects) (d : Bare.Dock S.s S.v.lamp)
    (e : p.val.tag.width = q.val.tag.width) (b : S.book.Go false p.val q.val f)
    (g : Foil S.U f) {x : Context M Idle} (k : x.OK S.s) (l : S.spot x p) (r : S.spot x q) :
    Foil S.U (f.wl x.sheet.box) ∧
      S.arrow x.sheet (S.book.arrow p q f) = S.reader.map _ _ (f.wl x.sheet.box) ∧
      IsIso (S.arrow x.sheet (S.book.arrow p q f)) := by
  have t := g.wl (Meter.ofMarked k.marked).clean (k.fresh l.use) (k.fresh r.use)
  have v := t.packets d (glint k l).relax (glint k r).relax
    (congrArg (x.sheet.tag.width + ·) e)
  rw [(h.page _ k).arrow l r b]
  exact ⟨t,rfl,⟨v.see (h.bright (glint k l))⟩⟩

lemma Detects.foil [RoofLaw] (h : S.Detects) (d : Bare.Dock S.s S.v.lamp)
    (e : p.val.tag.width = q.val.tag.width) (b : S.book.Go false p.val q.val f)
    (g : Foil S.U f) : IsIso (S.test.gen.map (S.book.arrow p q f)) := by
  let X := Taut.beam (S.book.arrow p q f)
  refine S.test.unit_of_null_cube X ((h.floats _).mp ?_) Taut.rod
  refine ⟨_,Usage.empty,fun x k _ _ => ?_⟩
  rintro ⟨u,j⟩
  apply j
  rw [Test.Reading.apply_tot]
  exact Taut.acyclic _ (h.glimpse d e b g k.toOK (u (⊥ : Vtx 1)) (u (⊤ : Vtx 1))).2.2

end

namespace Polish

variable (x : S.Packet)

private abbrev Fam := ∀ i, (x.val.box i).idx → Tokens

private def reset (A : Fam x) (w : Entry I Idle) : Sheet M.N Idle where
  box i := ⟨_,fun j => {(x.val.box i).term j with g := deg (A i j)}⟩
  tag := w

private def dial (A : Fam x) (w : Entry I Idle) (i : I) :
    Dial M i ((reset x A w).box i) (A i) (fun j => ((x.val.box i).term j).aux) :=
  ⟨Equiv.refl _,fun _ => ⟨rfl,.refl _⟩⟩

private lemma holds_reset (a : S.Ideal) {A : Fam x} {B} (r : S.Holds B)
    (h : ∀ i j, A i j ⊆ B i) (w : Entry I Idle) :
    S.Holds (reset x A w).box.use := by
  have k i : (reset x A w).box.use i ⊆ B i :=
    Batch.use_subset _ _ (fun j => by
      change undeg (deg (A i j)) ⊆ _
      rw [undeg_deg]; exact h i j)
  exact ⟨r.used.mono (.of_forall k), a.mono r.policy (.of_forall k)⟩

def span (x y : S.Packet) :=
  x.val.tag.width = y.val.tag.width ∧
    ∀ᶠ i in S.U.f, GildUp.Slot M i (x.val.box i) (y.val.box i)

private lemma fill (d : S.Depot) {A} (h : S.Used A) {w} (s : S.F.supports w) :
    ∃ (t : Term I Idle), t.OK S.s S.w.roles ∧ S.Holds t.text ∧
      apartFrom S.s t.text A ∧ t.tag.width = w := by
  obtain ⟨_,p,k,e,f,_⟩ := d.jump h s (e := fun j : Empty => j.elim) (fun j => j.elim)
  exact ⟨_,p,⟨p.usage,k⟩,e,f⟩

/-- Given a tester packet x, realize a homogeneous packet y of the
same width, and a third packet z obtained by union with a compensator.
Keep the same indices and auxiliary wires throughout. Then x, y each
span z by a gilded arrow. -/
lemma phase (d : S.Depot) (a : S.Ideal) :
    ∃ y z, S.E.program.ok y.val ∧ span x z ∧ span y z := by
  have p : S.OK x.val := x.ok
  obtain ⟨t,ht,ut,new,twidth⟩ := fill d p.usage p.approaches.supports
  have u := (holds x).join a ut
  obtain ⟨b,hb,ub,last,bwidth⟩ := fill d u.used p.approaches.supports.neg
  let X : Fam x := fun i j => word ((x.val.box i).term j)
  let Y : Fam x := fun i _ => t.text i
  let Z : Fam x := fun i j => X i j ∪ t.text i ∪ b.text i
  let w := x.val.tag + t.tag + b.tag
  have w0 : w.width = x.val.tag.width := by
    change x.val.tag.width + _ + _ = _
    rw [twidth,bwidth]; abel
  let y := reset x Y t.tag
  let z := reset x Z w
  have uy : S.Holds y.box.use := holds_reset x a ut (A := Y) (fun _ _ => le_rfl) _
  have uz : S.Holds z.box.use :=
    holds_reset x a (u.join a ub)
      (fun i j => Finset.union_subset_union
        (Finset.union_subset_union (x.val.box.subset_use i j) le_rfl) le_rfl) _
  have yp : Parcel M S.s S.w.roles y := by
    refine ⟨⟨ht.approaches,uy.used.toAllowed,?_⟩,uy.used,p.bound⟩
    filter_upwards [ht.width] with i h j
    dsimp only
    rw [show word ((y.box i).term j) = t.text i from undeg_deg _]
    exact ⟨rfl,h⟩
  suffices data : ∀ᶠ i in S.U.f,
      (∀ j, let v := (z.box i).term j
            deg (word v) = v.g ∧ w.width ≤ (word v).width ∧ (word v).width ≤ w.year i)
        ∧ GildUp.Slot M i (x.val.box i) (z.box i)
        ∧ GildUp.Slot M i (y.box i) (z.box i) by
    have oz : S.OK z :=
      ⟨⟨⟨(p.approaches.add ht.approaches).add hb.approaches,
          uz.used.toAllowed,data.mono fun _ => And.left⟩,uz.used,p.bound⟩,uz.policy⟩
    exact ⟨⟨y,.ofParcel yp,uy.policy⟩, ⟨z,oz⟩, S.E.ok_iff.mpr yp,
      ⟨w0.symm,data.mono fun _ h => h.2.1⟩,
      twidth.trans w0.symm,data.mono fun _ h => h.2.2⟩
  filter_upwards [p.term,new,last,ht.width,hb.width,ht.approaches.le,hb.approaches.le]
    with i row new last tw bw tl bl
  have d j : Disjoint (X i j) (t.text i) := new.symm.mono_left (x.val.box.subset_use ..)
  have e j : Disjoint (X i j ∪ t.text i) (b.text i) :=
    last.symm.mono_left (Finset.union_subset_union (x.val.box.subset_use ..) le_rfl)
  refine ⟨?_,⟨_,_,_,fun _ => t.text i ∪ b.text i,_,Dial.basic (fun j => (row j).1),
    dial x Z w i,?_,?_⟩, ⟨_,_,_,fun j => X i j ∪ b.text i,_,
      dial x Y t.tag i,dial x Z w i,?_,?_⟩⟩
  · intro j
    dsimp only
    rw [show word ((z.box i).term j) = X i j ∪ t.text i ∪ b.text i from undeg_deg _,
      Tokens.width_union (e j), Tokens.width_union (d j), tw,bw]
    exact ⟨rfl,add_le_add (add_le_add (row j).2.1 tl) bl,
      add_le_add (add_le_add (row j).2.2 le_rfl) le_rfl⟩
  · intro j
    rw [Tokens.width_union (Finset.disjoint_union_left.mp (e j)).2,tw,bw]
    simpa [twidth,bwidth] using add_le_add tl bl
  · intro j
    dsimp only [Z]
    rw [deg_union (Finset.disjoint_union_left.mp (e j)).2,deg_union (e j),deg_union (d j),
      add_assoc]
  · intro j
    rw [Tokens.width_union (Finset.disjoint_union_left.mp (e j)).1,bw]
    simpa [bwidth] using add_le_add (row j).2.1 bl
  · intro j
    dsimp only [Y,Z]
    rw [deg_union (Finset.disjoint_union_left.mp (e j)).1,deg_union (e j),deg_union (d j),
      ← add_assoc, add_comm (deg (t.text i))]

end Polish
end Stock

open PIT Supply Emission DG Stock

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable [FoilLaw] [RoofLaw]
variable {P : Bonus.Port K T} {s} (k : Hall P s) {π} (a : (stock P π).Arsenal s)

include k a

lemma Hall.beat {x y} (e : Polish.span (S := stock P π) x y) :
    Beaten P π x y := by
  obtain ⟨g,b,u⟩ := Foil.find (fun _ => (k.ready.key.aboard.furnished _).supply)
    k.ready.key.basic.bank e.2
  have v : (stock P π).book.Go false x.val y.val g := go e.1.le u
  have h := k.surf a
  refine ⟨e.1,_,h.detects.foil k.ready.dock e.1 v b,g,v,rfl,b,fun i l => ?_⟩
  have t : (roll P π).live i y := by
    change P.F.White (_ + y.val.tag.width)
    rw [← e.1]; exact l
  exact h.detects.glimpse k.ready.dock e.1 v b (h.context i)
    (h.glint i x l).1 (h.glint i y t).1

theorem Hall.gold (x : (stock P π).Packet) :
    ∃ y : Joint P π, ∃ z, Beaten P π x z ∧ Beaten P π y.right z :=
  let ⟨y,_,o,g,h⟩ := Polish.phase x a.depot a.toIdeal
  ⟨⟨_,o,y.ok⟩,_,k.beat a g,k.beat a h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
