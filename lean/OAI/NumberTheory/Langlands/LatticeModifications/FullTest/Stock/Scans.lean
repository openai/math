module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Reading.ReadsCube
import OAI.NumberTheory.Langlands.Cube.LayerEff

/-!
# Scanning glints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open Cube DG

lemma reassoc {s : Station I} {m} {p q r : Sheet M.N Idle}
    (h : Glint s m (p*(q*r))) : Glint s m (p*q*r) := by
  let x := p*q*r
  let y := p*(q*r)
  change Glint s m x
  change Glint s m y at h
  have e : x.tag = y.tag := add_assoc ..
  have d : Rib x.box y.box := Rib.assoc _ _ _
  have sub (i) : x.box.use i ⊆ y.box.use i := by
    refine Batch.use_subset _ _ fun j => ?_
    unfold word
    rw [(d.val i).degree j]
    exact Batch.subset_use ..
  refine ⟨⟨⟨?_, h.allowed.mono (.of_forall sub), ?_⟩,
    h.regular.mono (.of_forall sub), ?_, ?_⟩, ?_⟩
  · rw [e]; exact h.approaches
  · rw [e]
    filter_upwards [h.term] with i a j
    dsimp only
    rw [word, (d.val i).degree j]
    exact a _
  · filter_upwards [h.badge] with i a
    refine ⟨fun j => ?_,a.2⟩
    rw [word, (d.val i).degree j]
    exact a.1 _
  · have : weight M x.box = weight M y.box := by
      change weight M ((p.box.mul q.box).mul r.box) =
        weight M (p.box.mul (q.box.mul r.box))
      funext i
      simp [weight_mul, mul_assoc]
    rw [this]
    exact h.mass
  · rw [e]; exact h.white

variable [Serre.Available.{0}]

abbrev Fit (S : Stock M) (p : Sheet M.N Idle) : Prop :=
  (S.U.ranked _).ok (S.v.obj p.box)

-- `⟶` notation rather than Mor.
abbrev see (S : Stock M) (p q : Sheet M.N Idle) (f : MX M p.box q.box) :
    S.reader.obj p ⟶ S.reader.obj q :=
  S.reader.map p q f

section
variable {p q r t : Sheet M.N Idle}

open Shuttle

lemma see_eq {f g} (h : S.Null (f-g)) : S.see p q f = S.see p q g := by
  apply total_ae
  filter_upwards [h.map] with i w
  rw [← sub_add_cancel f g, Viewer.map_add, w, zero_add]

lemma see_id (x : S.Fit p) : S.see p p (MX.id _ _) = 𝟙 _ := postmark_id x

lemma see_comp (x : S.Fit p) (y : S.Fit q) (z : S.Fit r) (f g) :
    S.see p q f ≫ S.see q r g = S.see p r (f.seq g) := (postmark_seq x y z f g).symm

lemma see_add (f g) : S.see p q (f+g) = S.see p q f + S.see p q g := postmark_add ..

lemma see_square (x : S.Fit p) (y : S.Fit q) (z : S.Fit r) (w : S.Fit t)
    {a b f g} (h : MX.seq a g = MX.seq f b) :
    S.see p q a ≫ S.see q t g = S.see p r f ≫ S.see r t b := by
  rw [see_comp x y w, see_comp x z w, h]

@[implicit_reducible]
def seeIso (x : S.Fit p) (y : S.Fit q) {f : MX M p.box q.box} {g}
    (a : MX.seq f g = MX.id _ _)
    (b : MX.seq g f = MX.id _ _) : S.reader.obj p ≅ S.reader.obj q where
  hom := S.see p q f
  inv := S.see q p g
  hom_inv_id := by rw [see_comp x y x, a, see_id x]
  inv_hom_id := by rw [see_comp y x y, b, see_id y]
end

lemma arrow_of {p q : S.Packet} {f} (h : S.book.Go false p.val q.val f)
    (u : Sheet M.N Idle) :
    S.arrow u (S.book.arrow p q f) = S.see _ _ (f.wl u.box) := by
  apply see_eq
  rw [← MX.wl_sub]
  exact (((arrow_eq (S.book.go_rep _) h).mp (S.book.arrow_rep _))).wl _

lemma proper {u} {D : S.Packet → Prop} (h : ∀ p, D p → S.Fit (u * p.val)) :
    S.Proper u D where
  arrow _ _ _ hf := arrow_of hf u
  id p a := by
    rw [← S.book.arrow_id, arrow_of (.id _), MX.wl_id]
    exact see_id (h p a)
  add _ _ f g := by
    have v := S.book.go_rep f
    have w := S.book.go_rep g
    rw [← S.book.arrow_rep f, ← S.book.arrow_rep g, ← map_add, arrow_of (v.add w),
      arrow_of v, arrow_of w, MX.wl_add, see_add]
  comp {p q r} a b c f g := by
    have v := S.book.go_rep f
    have w := S.book.go_rep g
    rw [← S.book.arrow_rep f, ← S.book.arrow_rep g, S.book.arrow_comp v w,
      arrow_of (.seq q.ok v w), arrow_of v, arrow_of w, MX.wl_seq]
    exact (see_comp (h p a) (h q b) (h r c) _ _).symm

omit [Serre.Available.{0}] in
lemma glint {x} (a : Context.OK S.s x) {p} (u : S.spot x p) :
    Glint S.s x.stamp.mark (x.sheet * p.val) := ⟨(broad p).meter a u.use,u.white⟩

structure Check (S : Stock M) : Prop where
  bright : S.Bright
  dust {m p} (h : Glint S.s m p) (z : HasMass S.s m p.box 0) :
    Limits.IsZero (S.reader.obj p)
  cast {m p n} {c : Convoy M Idle n} (h : S.Cast c)
    (d : ∀ v, Glint S.s m (p * c.board.obj v)) :
    S.reader.Exact (c.board.wl p)

namespace Check

open cpx

variable (c : S.Check) {n} {X : Board M Idle n} (r : S.book.Runs X)
  {m : I → Marker} {u : Sheet M.N Idle}

include c in
private lemma pass {v} {D}
    (tile : S.book.Tile X)
    (mass : HasMass S.s m u.box v)
    (d : ∀ v, Glint S.s m (u * X.obj v))
    (h : S.Proper u D)
    (cov : ∀ v, D (r.cube.obj v)) :
    Acyclic (tot (h.reading.diagram r.cube cov)) := by
  induction tile generalizing v D u with
  | @root X _ j =>
    rcases j with ⟨rfl,z⟩ | ⟨C,i,_,rfl⟩
    · have zero (q : Vtx 0) : Limits.IsZero ((h.reading.diagram r.cube cov).obj q) :=
        c.dust (d q) (by
          have t := mass_mul mass (broad (r.cube.obj q))
          have zq : rank M S.U (r.cube.obj q).val.box = 0 := by
            rw [Subsingleton.elim q ⊥]; exact z
          rw [zq,mul_zero] at t; exact t)
      exact fun _ => eff_iff.mpr fun _ _ _ => ⟨_,𝟙 _,inferInstance,fun _ => 0,
        fun _ _ => rfl,fun q => (zero q).eq_of_tgt ..⟩
    · rw [acyclic_tot_iff]
      let Y := h.reading.diagram r.cube cov
      have e : cellEdge Y =
          fun v w g => S.reader.map _ _ (MX.wl u.box (C.board.map g.le)) := by
        funext v w g
        exact h.arrow (cov v) (cov w) (r.go g.le)
      rw [e]
      exact c.cast i d
  | @wl X p r' ok _ ih =>
    let D' := fun q : S.Packet => Glint S.s m (u * p * q.val)
    have d' (v) : D' (r'.cube.obj v) := reassoc (d v)
    have h' : S.Proper (u*p) D' := proper (fun _ ok => c.bright ok)
    refine Test.Reading.acyclic_tot_iso ?_
      (ih r' (u := u*p) (mass_mul mass (broad (S := S) ⟨_,ok⟩)) d' h' d')
    let rib (v) := Rib.assoc u.box p.box (X.obj v).box
    refine NatIso.ofComponents (fun v =>
      seeIso (c.bright (d' v)) (c.bright (d v)) (rib v).hom_inv (rib v).inv_hom)
      (fun {v w} g => ?_)
    change S.arrow (u*p) (S.book.arrow _ _ _) ≫ _ = _ ≫ S.arrow u (S.book.arrow _ _ _)
    rw [arrow_of (r'.go (Cube.le g)), arrow_of (r.go (Cube.le g))]
    exact see_square (c.bright (d' v)) (c.bright (d' w)) (c.bright (d v)) (c.bright (d w))
      (Rib.assoc_right _ _ _).symm

include c in
theorem scans : S.Scans where
  bright := c.bright
  page x h := proper fun _ a => c.bright (glint h a)
  primitive dom _ mass := by
    refine ⟨proper (fun p a => c.bright (dom p a)), ?_⟩
    rintro _ ⟨n,X,r,t,rfl⟩ w
    rw [Test.Reading.apply_tot]
    exact pass c r t mass (fun v => dom _ (w v)) _ _

end Check

namespace Scans

variable (c : S.Scans) {x : Context M Idle}

@[implicit_reducible]
def read (a : x.OK S.s) := (c.page x a).reading

lemma fit (a : x.OK S.s) {p} (d : (c.read a).dom p) :
    S.Fit (x.sheet * p.val) :=
  c.bright (glint a d)

lemma basic (a : x.OK S.s) : (c.read a).Basic := by
  obtain ⟨_,h⟩ := c.primitive (fun _ => glint a) a.hasMass
  exact h

lemma reads (a : x.OK S.s) (X) : S.Reads X x ↔ ¬ (c.read a).Bad X :=
  ⟨fun h => h _, fun h _ => h⟩

end Scans

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
