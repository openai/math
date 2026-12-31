module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Transporting books and mills

Isomorphism matches over F preserve all equations, so preserve validity, etc.
For faithful, conservative F, they also reflect.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {K N : Ac.{0}} [Tensor K] [Tensor N]

namespace TFun

variable (F : TFun K N)
variable {X Y : K} {X' Y' : N}

structure Detects : Prop where
  faith {X Y : K} (f g : Mor X Y) : F.map f = F.map g → f = g
  iso {X Y : K} (f : Mor X Y) : (F.map f).IsIso → f.IsIso

structure Tracks (a b : Prop) : Prop where
  send : a → b
  pull : F.Detects → b → a

variable {F}

theorem Tracks.and {a b a' b'} (p : F.Tracks a b) (q : F.Tracks a' b') :
    F.Tracks (a ∧ a') (b ∧ b') :=
  ⟨fun x => ⟨p.send x.1, q.send x.2⟩, fun d x => ⟨p.pull d x.1, q.pull d x.2⟩⟩

theorem Tracks.all {ι : Sort*} {a b : ι → Prop} (p : ∀ i, F.Tracks (a i) (b i)) :
    F.Tracks (∀ i, a i) (∀ i, b i) :=
  ⟨fun x i => (p i).send (x i), fun d x i => (p i).pull d (x i)⟩

variable {p : Mor (F X) X'} {q : Mor (F Y) Y'} {f : Mor X Y} {f' : Mor X' Y'}

theorem Matches.eqn (h : F.Matches p q f f') {g g'} (k : F.Matches p q g g')
    (a : p.IsIso) (b : q.IsIso) :
    F.Tracks (f = g) (f' = g') :=
  ⟨h.unique k a, fun d e => d.faith _ _
    (b.cancel_right.mp (by rw [h.eq, k.eq, e]))⟩

theorem Matches.invbl (h : F.Matches p q f f') (a : p.IsIso) (b : q.IsIso) :
    F.Tracks f.IsIso f'.IsIso :=
  ⟨h.iso a b, fun d e => d.iso _ (.of_seq_left (by rw [h.eq]; exact a.seq e) b)⟩

theorem pairIso (a : p.IsIso) (b : q.IsIso) : (F.pairWire p q).IsIso :=
  (F.mul ..).inv_isIso.seq (a.iso.tensor b.iso).hom_isIso

theorem bipIsoWire (a : p.IsIso) (b : q.IsIso) : (F.bipWire p q).IsIso :=
  (F.bipIso ..).hom_isIso.seq (bip.iso a.iso b.iso).hom_isIso

theorem sumIso {ι : Type} [Finite ι] {X : ι → K} {X' : ι → N}
    {p : ∀ i, Mor (F (X i)) (X' i)} (a : ∀ i, (p i).IsIso) : (F.sumWire p).IsIso :=
  (F.biproIso ..).hom_isIso.seq (bipro.iso fun i => (a i).iso).hom_isIso

end TFun

namespace LatticeModifications

open TFun

variable {F : TFun K N} {α : Type}

namespace Book
variable {b : Book K α} {c : Book N α}
variable {x : ∀ A, Mor (F (b.v A)) (c.v A)}

structure Sends (b : Book K α) (c : Book N α) (F : TFun K N)
    (x : ∀ A, Mor (F (b.v A)) (c.v A)) : Prop where
  iso (A) : (x A).IsIso
  unit : F.Matches F.unit.inv (x ∅) b.unit c.unit
  mul (A B C) : F.Matches (F.pairWire (x A) (x B)) (x C) (b.mul A B C) (c.mul A B C)

mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.LatticeModifications.Book.Valid OAI.NumberTheory.Langlands.LatticeModifications.Book.valid_iff
mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.LatticeModifications.Book.Strong OAI.NumberTheory.Langlands.LatticeModifications.Book.strong_iff

theorem Sends.valid [DecidableEq α] (s : b.Sends c F x) (W) :
    F.Tracks (b.Valid W) (c.Valid W) := by
  rw [valid_iff, valid_iff]
  refine Tracks.and (s.unit.invbl F.unit.inv_isIso (s.iso _)) (.and ?_ (.and ?_ (.and ?_ ?_)))
  · repeat' apply Tracks.all; intro
    rename_i A B C D E H ab dc bc ae wh
    exact (((s.mul A B D).wr (x C)).seq (s.mul D C H)).eqn
      ((Matches.assoc ..).seq (((s.mul B C E).wl (x A)).seq (s.mul A E H)))
      (pairIso (pairIso (s.iso _) (s.iso _)) (s.iso _)) (s.iso _)
  · repeat' apply Tracks.all; intro
    rename_i A B C ab c
    exact (s.mul A B C).eqn ((Matches.braid ..).seq (s.mul B A C))
      (pairIso (s.iso _) (s.iso _)) (s.iso _)
  · repeat' apply Tracks.all; intro
    rename_i A a
    exact ((s.unit.wr (x A)).seq (s.mul ∅ A A)).eqn (Matches.lunit ..)
      (pairIso F.unit.inv_isIso (s.iso _)) (s.iso _)
  · repeat' apply Tracks.all; intro
    rename_i A a
    exact ((s.unit.wl (x A)).seq (s.mul A ∅ A)).eqn (Matches.runit ..)
      (pairIso (s.iso _) F.unit.inv_isIso) (s.iso _)

theorem Sends.strong [DecidableEq α] (s : b.Sends c F x) (W) :
    F.Tracks (b.Strong W) (c.Strong W) := by
  rw [strong_iff, strong_iff]
  refine Tracks.and (s.valid W) ?_
  repeat' apply Tracks.all; intro
  exact (s.mul ..).invbl (pairIso (s.iso _) (s.iso _)) (s.iso _)

theorem Sends.separates {b : Book K Badge} {c : Book N Badge} {x}
    (s : b.Sends c F x) (W) : F.Tracks (b.Separates W) (c.Separates W) := by
  unfold Separates
  repeat' apply Tracks.all; intro
  exact (s.mul ..).invbl (pairIso (s.iso _) (s.iso _)) (s.iso _)

end Book

namespace Dust.Mill.Link

variable {m : Mill K α} {n : Mill N α}

abbrev cellCol [DecidableEq α] (x : m.Link n F) (c : Cell α) :
    Mor (F (m.cell c).col) (n.cell c).col := x.col c.A c.G c.G

structure Sends (x : m.Link n F) : Prop where
  base : m.b.Sends n.b F x.base
  carrier : m.r.book.Sends n.r.book F x.car
  spin (H j) : x.Turn H j

variable {x : m.Link n F}

namespace Sends

variable (s : x.Sends)
include s

theorem term (A H) : (x.term A H).IsIso :=
  pairIso (s.base.iso _) (s.carrier.iso _)

theorem emit (A B H j k) : x.Emit A B H j k :=
  x.emit (s.spin ..) (s.base.mul ..) k

variable [DecidableEq α]

theorem col (A H G) : (x.col A H G).IsIso := sumIso fun _ => s.term ..
theorem row (A H G) : (x.row A H G).IsIso := sumIso fun _ => s.term ..

mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.LatticeModifications.RotorSet.Valid OAI.NumberTheory.Langlands.LatticeModifications.RotorSet.valid_iff
mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Valid OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.valid_iff

theorem valid (W) : F.Tracks (m.Valid W) (n.Valid W) := by
  rw [valid_iff, valid_iff, RotorSet.valid_iff, RotorSet.valid_iff]
  refine Tracks.and (s.base.valid _) (.and (s.carrier.strong _) ?_)
  repeat' apply Tracks.all; intro
  rename_i A B C j ab c j_in
  exact ((s.carrier.mul A B C).seq (s.spin C j)).eqn
    ((Matches.wr (s.spin A j) (x.car B)).seq
      ((Matches.assoc ..).seq ((s.carrier.mul A B C).wl (x.double j))))
    (pairIso (s.carrier.iso _) (s.carrier.iso _))
    (pairIso (bipIsoWire (s.base.iso _) (s.base.iso _)) (s.carrier.iso _))

omit [DecidableEq α] s in
theorem _root_.OAI.NumberTheory.Langlands.TFun.Matches.interchange {W X Y Z W' X' Y' Z'}
    (p : Mor (F W) W') (q : Mor (F X) X') (r : Mor (F Y) Y') (t : Mor (F Z) Z') :
    F.Matches (F.pairWire (F.pairWire p q) (F.pairWire r t))
      (F.pairWire (F.pairWire p r) (F.pairWire q t))
      (tInterchange ..).hom (tInterchange ..).hom :=
  (Matches.assoc ..).seq <|
    (((Matches.assoc ..).inv.seq (((Matches.braid F q r).wr t).seq
      (Matches.assoc ..))).wl p).seq (Matches.assoc ..).inv

omit [DecidableEq α] in
theorem mul (c d e) :
    F.Matches (F.pairWire (x.term c.A c.G) (x.term d.A d.G)) (x.term e.A e.G)
      (m.mul c d e) (n.mul c d e) :=
  (Matches.interchange ..).seq
    ((s.base.mul c.A d.A e.A).tensor (s.carrier.mul c.G d.G e.G))

end Sends
end Dust.Mill.Link

namespace Dust.Weave

variable [DecidableEq α] {v : Weave K α} {w : Weave N α}

structure Sends (v : Weave K α) (w : Weave N α)
    (x : v.toMill.Link w.toMill F) (y : ∀ c, Mor (F (v.v c)) (w.v c)) : Prop where
  mill : x.Sends
  iso (c) : (y c).IsIso
  inc (c) : F.Matches (y c) (x.cellCol c) (v.inc c) (w.inc c)
  retract (c) : F.Matches (x.cellCol c) (y c) (v.retract c) (w.retract c)

mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.LatticeModifications.Dust.Weave.Cycles OAI.NumberTheory.Langlands.LatticeModifications.Dust.Weave.cycles_iff
mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.LatticeModifications.Dust.Weave.Valid OAI.NumberTheory.Langlands.LatticeModifications.Dust.Weave.valid_iff

namespace Sends

variable {x : v.toMill.Link w.toMill F} {y} (s : v.Sends w x y)
include s

theorem coord (c i) :
    F.Matches (y c) (x.term c.A c.G) (v.coord c i) (w.coord c i) :=
  (s.inc c).seq (Matches.proj F (fun _ => x.term c.A c.G) i)

theorem mult (c d e) :
    F.Matches (F.pairWire (y c) (y d)) (y e) (v.mult c d e) (w.mult c d e) :=
  (Matches.sumLift fun i : Bits e.G =>
    ((s.coord c (i.res _)).tensor (s.coord d (i.res _))).seq (s.mill.mul c d e)).seq (s.retract e)

theorem valid (B) : F.Tracks (v.Valid B) (w.Valid B) := by
  rw [valid_iff, valid_iff, cycles_iff, cycles_iff]
  refine Tracks.and (.and (s.mill.valid _) (.and ?_ ?_)) (.and ?_ ?_)
  · repeat' apply Tracks.all; intro
    exact ((s.inc _).seq (s.retract _)).eqn (Matches.id ..) (s.iso _) (s.iso _)
  · repeat' apply Tracks.all; intro
    rename_i c hc
    exact ((s.inc c).seq (x.d fun _ _ _ => s.mill.emit ..)).eqn (Matches.zero ..)
      (s.iso _) (s.mill.row ..)
  · repeat' apply Tracks.all; intro
    exact ((s.retract _).seq (s.inc _)).eqn (Matches.id ..)
      (s.mill.col ..) (s.mill.col ..)
  · repeat' apply Tracks.all; intro
    rename_i c d e j he i
    exact ((s.mult c d e).seq (s.coord e i)).eqn
      (((s.coord c (i.res _)).tensor (s.coord d (i.res _))).seq (s.mill.mul c d e))
      (pairIso (s.iso _) (s.iso _)) (s.mill.term ..)

end Sends

theorem Sends.separates {v : Weave K Badge} {w : Weave N Badge}
    {x : v.toMill.Link w.toMill F} {y} (s : v.Sends w x y) (B) :
    F.Tracks (v.Separates B) (w.Separates B) := by
  unfold Separates
  repeat' apply Tracks.all; intro
  exact (s.mult ..).invbl (pairIso (s.iso _) (s.iso _)) (s.iso _)

end Dust.Weave
end LatticeModifications
end OAI.NumberTheory.Langlands

