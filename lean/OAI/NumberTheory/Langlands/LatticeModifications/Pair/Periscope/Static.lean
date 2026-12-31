module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Periscope
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage

/-!
# From static reads to a stage

We use the performance action to define the seed on a wire.
With detection on these arrows, static extends it from passive wires
to the pocket.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA

universe u

namespace Periscope

variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {y : ActionA E S}
  {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region} {I : Type u}

section go

variable {C : Ac.{0}} {x : ActionA C S} {seed : C}
variable (t : Periscope F x y seed) (z : (regular S).ModData y F)

lemma go_natural {a b : S} (f : Mor a b) :
    F.map (t.wire ◁ₐ f) ≫ₐ (t.go z b).hom =
      (t.go z a).hom ≫ₐ t.view.map (x.map (aid _) f) := by
  have l := z.natural (aid t.wire) f
  have r := t.act.natural (aid seed) f
  rw [AF.map_aid] at l r
  change _ = _ ≫ₐ F.map (t.wire ◁ₐ f) at l
  have sw : y.map (aid _) f ≫ₐ y.map t.read.hom (aid _) =
      y.map t.read.hom (aid _) ≫ₐ y.map (aid _) f := (y.leftAT _).natural _
  change _ ≫ₐ (z.move _ b).inv ≫ₐ y.map t.read.hom (aid _) ≫ₐ (t.act.move _ _).hom =
    ((z.move _ a).inv ≫ₐ y.map t.read.hom (aid _) ≫ₐ (t.act.move _ _).hom) ≫ₐ _
  apply (z.move t.wire a).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← l, Mor.seq_assoc, IsoA.hom_inv_seq,
    ← Mor.seq_assoc, sw, Mor.seq_assoc, r]
  simp only [Mor.seq_assoc, IsoA.hom_inv_seq]

lemma go_unit :
    (t.go z (tUnit S)).hom ≫ₐ t.view.map (x.unit seed).hom =
      F.map (tRUnit _).hom ≫ₐ t.read.hom := by
  have eq : (z.move _ _).hom ≫ₐ F.map (tRUnit t.wire).hom =
      (y.unit _).hom := z.unit _
  apply (z.move t.wire (tUnit S)).hom_isIso.cancel_left.mp
  change _ ≫ₐ ((z.move _ _).inv ≫ₐ y.map t.read.hom (aid _) ≫ₐ (t.act.move _ _).hom) ≫ₐ _ = _
  rw [Mor.seq_assoc, IsoA.hom_inv_seq, Mor.seq_assoc, t.act.unit,
    y.unit_nat, ← eq, Mor.seq_assoc]

variable {z} {v : I → Periscope F x y seed}

namespace Reads

lemma passive {a b : S} (f : Mor a b) :
    Reads v z A (F.map f) (x.map (aid _) f) := by
  intro i
  rw [A.wl_passive]
  exact ((v i).go_natural z f).symm

lemma ident (a : S) : Reads v z A (aid (F a)) (aid _) := by
  intro i
  rw [AF.map_aid, A.wl_aid, Mor.seq_aid, Mor.aid_seq]

variable {a b c : S} {p p' : Mor (F a) (F b)} {q : Mor (F b) (F c)}
  {f f' : Mor (x seed a) (x seed b)} {g : Mor (x seed b) (x seed c)}

lemma seq (h : Reads v z A p f) (k : Reads v z A q g) : Reads v z A (p ≫ₐ q) (f ≫ₐ g) := by
  intro i
  rw [AF.map_seq, ← Mor.seq_assoc, h, Mor.seq_assoc, k, A.wl_seq, Mor.seq_assoc]

lemma add (h : Reads v z A p f) (k : Reads v z A p' f') : Reads v z A (p+p') (f+f') := by
  intro i
  rw [AF.map_add, Mor.seq_add, h, k, A.wl_add, Mor.add_seq]

lemma unique (h : Reads v z A p f) (k : Reads v z A p f') (det : Detects v) : f = f' :=
  det fun i => ((v i).go z a).hom_isIso.cancel_left.mp ((h i).trans (k i).symm)

end Reads

variable (h : Static v z d r) (det : Detects v)
open Pocket

include h

def liftArrow {a b : Pocket d r} (p : Mor a b) :
    Mor (x seed a) (x seed b) :=
  (h p.1 p.2).choose

lemma lift_reads {a b : Pocket d r} (p : Mor a b) :
    Reads v z A ((forget d r).map p) (liftArrow h p) :=
  (h p.1 p.2).choose_spec

def liftPocket (det : Detects v) : AF (Pocket d r) C where
  obj a := x seed a
  map := liftArrow h
  map_aid a := (lift_reads h _).unique (Reads.ident (Pocket.wire d r a)) det
  map_seq f g := (lift_reads h _).unique ((lift_reads h f).seq (lift_reads h g)) det
  map_add f g := (lift_reads h _).unique ((lift_reads h f).add (lift_reads h g)) det

def patchRead (i : I) :
    AI (left d r (v i).wire) ((liftPocket h det).seq (v i).view) where
  app a := (v i).go z a
  natural p := (lift_reads h p i).symm

lemma lift_passive {a b} (f : Mor a b) :
    (liftPocket h det).map ((passive d r).map f) = x.map (aid _) f :=
  (lift_reads h _).unique (Reads.passive f) det

end go

section

variable {C : TriCat.{0}} {x : ActionA C.ac S} {seed : C.ac}
  {v : I → Periscope F x y seed} {z : (regular S).ModData y F}

variable (h : Static v z d r) (det : Detects v)

def stage : Stage d r C I where
  cast := liftPocket h det
  view i := (v i).view
  wire i := (v i).wire
  read := patchRead h det

def atSeed : IsoA (stage h det).seed seed := x.unit seed

lemma atSeed_first (i : I) :
    ((stage h det).first i).hom ≫ₐ (v i).view.map (atSeed h det).hom =
      (v i).read.hom := by
  change (F.map (tRUnit _).inv ≫ₐ ((v i).go z (tUnit S)).hom) ≫ₐ
    (v i).view.map (x.unit seed).hom = _
  rw [Mor.seq_assoc, go_unit, ← Mor.seq_assoc, ← F.map_seq, IsoA.inv_hom, F.map_aid,
    Mor.aid_seq]

def ScalarReading (t : Periscope F x y seed) (A : Active F)
    (p : Mor (F (tUnit S)) (F (tUnit S))) (f : Mor seed seed) : Prop :=
  F.map (tRUnit _).hom ≫ₐ t.read.hom ≫ₐ t.view.map f =
    A.wl t.wire p ≫ₐ F.map (tRUnit _).hom ≫ₐ t.read.hom

set_option backward.isDefEq.respectTransparency.types false in
lemma atSeed_scalar (f : Mor seed seed) (p : Mor (Pocket.unit d r) (Pocket.unit d r))
    (test : ∀ i, (v i).ScalarReading A ((Pocket.forget d r).map p) f) :
    (stage h det).cast.map p ≫ₐ (atSeed h det).hom = (atSeed h det).hom ≫ₐ f := by
  let u := x.unit seed
  have m : Reads (a := tUnit S) (b := tUnit S) v z A ((Pocket.forget d r).map p) (u.hom ≫ₐ f ≫ₐ u.inv) := by
    intro i
    apply ((v i).view.iso u).hom_isIso.cancel_right.mp
    rw [AF.iso_hom, Mor.seq_assoc, ← AF.map_seq, Mor.seq_assoc, Mor.seq_assoc f,
      u.inv_hom, Mor.seq_aid, AF.map_seq, ← Mor.seq_assoc, Mor.seq_assoc (A.wl _ _)]
    rw [(v i).go_unit z, Mor.seq_assoc]
    exact test i
  change liftArrow h p ≫ₐ u.hom = u.hom ≫ₐ f
  erw [(lift_reads h p).unique m det, Mor.seq_assoc, Mor.seq_assoc, u.inv_hom, Mor.seq_aid]
  rfl

end

end Periscope
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
