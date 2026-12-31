module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Arrows
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestWidths
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Arsenal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Addr

/-!
# Packet rules, inventory and coherence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

abbrev tokens (p : S.Packet) : Addr I := p.val.box.use

lemma ok (p : S.Packet) : S.OK p.val := p.ok

lemma broad (p : S.Packet) : Broad M S.s S.w.roles p.val := (ok p).toBroad

lemma clean (p : S.Packet) : p.val.box.Clean S.U := (broad p).clean

lemma OK.one (a : S.Ideal) : S.OK 1 :=
  ⟨.one, show S.policy (Batch.unit _).use from by rw [Batch.use_unit]; exact a.empty⟩

lemma OK.mul {p q} (hp : S.OK p) (hq : S.OK q) (a : S.Ideal)
    (d : Away S.s p.box.use q.box.use) :
    S.OK (p*q) :=
  ⟨hp.toBroad.mul hq.toBroad d,
    a.mono (a.union hp.policy hq.policy) (hp.clean.use_mul hq.clean)⟩

/-- Available under policy. -/
structure Holds (S : Stock M) (A : Addr I) : Prop where
  used : S.Used A
  policy : S.policy A

variable (a : S.Ideal) {p q r : S.Packet} {A B : Addr I}

lemma holds (p : S.Packet) : S.Holds (tokens p) := ⟨(broad p).usage, (ok p).policy⟩

lemma Holds.join (a : S.Ideal) (h : S.Holds A) (g : S.Holds B) :
    S.Holds (together A B) :=
  ⟨h.used.union g.used, a.union h.policy g.policy⟩

include a in
lemma hold_set (L : Set S.Packet) (fin : L.Finite) :
    ∃ A, S.Holds A ∧ ∀ p ∈ L, In S.s (tokens p) A := by
  induction L, fin using Set.Finite.induction_on with
  | empty => exact ⟨_,⟨Usage.empty, a.empty⟩, fun _ h => h.elim⟩
  | @insert p _ _ _ ih =>
    obtain ⟨A,h,i⟩ := ih
    refine ⟨_, h.join a (holds p), ?_⟩
    rintro q (rfl|hq)
    · exact .right ..
    · exact (i q hq).trans (.left ..)

lemma apart (d : Compatible p q) : Away S.s (tokens p) (tokens q) :=
  (clean p).fresh (clean q) (clean (pair d))

include a in
lemma compat (d : Away S.s (tokens p) (tokens q)) : Compatible p q :=
  (ok p).mul (ok q) a d

lemma pair_in (d : Compatible p q) :
    In S.s (tokens (pair d)) (together (tokens p) (tokens q)) :=
  (clean p).use_mul (clean q)

abbrev one : S.Packet := ⟨1,.one a⟩

lemma tokens_one : tokens (one a) = fun _ => ∅ := Batch.use_unit

lemma one_com (p : S.Packet) : Compatible (one a) p := by
  apply compat a
  rw [tokens_one]
  exact (Away.empty _).symm

include a in
lemma swap (d : Compatible p q) : Compatible q p := compat a (apart d).symm

lemma rib_go {p q : Sheet M.N Idle} (d : Rib p.box q.box) (e : p.tag.width = q.tag.width) :
    S.book.Go false p q d.hom := go e.le d.uses_hom

@[implicit_reducible]
def rib (d : Rib p.val.box q.val.box) (e : p.val.tag.width = q.val.tag.width) : p ≅ q :=
  Program.arrowIso (rib_go d e) (go e.ge d.uses_inv) (by rw [d.hom_inv]) (by rw [d.inv_hom])

@[implicit_reducible]
def braid (d : Compatible p q) : pair d ≅ pair (swap a d) :=
  rib (Rib.braid _ _) (add_comm ..)

@[implicit_reducible]
def left (p : S.Packet) : pair (one_com a p) ≅ p :=
  rib (Rib.left _) (zero_add ..)

lemma left_nat (f : p ⟶ q) :
    whisk (one_com a p) (one_com a q) f ≫ (left a q).hom = (left a p).hom ≫ f := by
  have h := S.book.go_rep f
  rw [← S.book.arrow_rep f, whisk_arrow _ _ h]
  refine Program.arrow_square (go_wl h _) h (rib_go _ (zero_add _)) (rib_go _ (zero_add _)) ?_
  rw [Rib.left_nat]
  exact .refl _

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
