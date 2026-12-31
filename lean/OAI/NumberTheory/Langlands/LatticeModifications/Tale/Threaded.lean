module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Scene
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Thread associativity across a move -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open scoped Ac

section
variable {A C D : Ac} [Tensor A]
  {s : ActionA C A} {t : ActionA D A} {F : AF C D}
  (v : s.Move t F)

@[expose] def Cross (x : C) (a b : A) : Prop :=
  t.map (v.app x a).hom (aid b) ≫ₐ (v.app _ _).hom ≫ₐ F.map (s.assoc x a b).hom =
    (t.assoc _ _ _).hom ≫ₐ (v.app _ _).hom

namespace Cross

variable {x x' x'' : C} {y y' y'' : D}
  {p : Mor y (F x)} {p' : Mor y' (F x')} {p'' : Mor y'' (F x'')}
  {f : Mor x x'} {f' : Mor x' x''} {g : Mor y y'} {g' : Mor y' y''}

@[expose] def Turn (p : Mor y (F x)) (p' : Mor y' (F x')) (f : Mor x x') (g : Mor y y') : Prop :=
  p ≫ₐ F.map f = g ≫ₐ p'

@[expose] def lift (p : Mor y (F x)) (a : A) :=
  t.map p (aid a) ≫ₐ (v.app x a).hom

lemma Turn.seq (h : Turn p p' f g) (k : Turn p' p'' f' g') :
    Turn p p'' (f ≫ₐ f') (g ≫ₐ g') := by
  rw [Turn,AF.map_seq, ← Mor.seq_assoc,h,Mor.seq_assoc,k,Mor.seq_assoc]

lemma trim (k : Turn p' p'' f' g') (i : f'.IsIso)
    (h : Turn p p'' (f ≫ₐ f') (g ≫ₐ g')) : Turn p p' f g := by
  unfold Turn
  apply (F.map_isIso i).cancel_right.mp
  rw [Mor.seq_assoc,← F.map_seq,h,Mor.seq_assoc,Mor.seq_assoc,k]

lemma Turn.rise (h : Turn p p' f g) {a b} (i : Mor a b) :
    Turn (lift v p a) (lift v p' b) (s.map f i) (t.map g i) := by
  have n : t.map (F.map f) i ≫ₐ _ = _ := v.natural f i
  rw [Turn,lift,lift,Mor.seq_assoc]
  erw [← n, ← raₐ% t.map_seq, ← raₐ% t.map_seq,h,Mor.aid_seq,Mor.seq_aid]

lemma test_cross (a b) (iso : p.IsIso)
    (h : Turn (lift v (lift v p a) b) (lift v p (a ⊗ₒ b))
      (s.assoc x a b).hom (t.assoc y a b).hom) :
    Cross v x a b := by
  have i : (t.map (t.map p (aid a)) (aid b)).IsIso :=
    (t.right b).map_isIso ((t.right a).map_isIso iso)
  apply i.cancel_left.mp
  erw [← raₐ% t.map_seq,Mor.seq_aid,raₐ% t.assoc_nat,
    ← Mor.seq_assoc, show aid a ⊗ₐ aid b = aid _ from (tLeft a).map_aid b]
  exact h

end Cross
end

open PIT DG _root_.CategoryTheory
set_option backward.isDefEq.lazyProjDelta false

@[expose] def Threaded : Prop :=
  ∀ {I D D' ι : Type} [AddCommGroup D] [AddCommGroup D']
    {M : Machine I} {R : M.Revision}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] {U : UFrame I}
    {s : Bench.Setting U M.bench}
    {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
    {c : s.Tinsel A} {L : Lab ι} {m : Seal.Mode}
    {a : Pan f L m c} {b : Pan f' L m c}
    {j : (pin f U).hedge.Includes (pin f' U).hedge}
    {k : (relief (pin f U).eff).Map (relief (pin f' U).eff)}
    {d : ((pin f U).venue L m).C ⟶ ((pin f' U).venue L m).C}
    {g : ((pin f U).gen L m).post d.h ≅ ((pin f' U).gen L m).pre (j.graph.box k)}
    {v : a.e.action.Move b.e.action (acFunctor d.h)},
    a.Ready → b.Ready → Copy a b j k d g v →
    ∀ x t u, Cross v ((pin f U).X L m x) (c.via t) (c.via u)

variable {I D D' ι : Type} [AddCommGroup D] [AddCommGroup D']
  {M : Machine I} {R : M.Revision}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] {U : UFrame I}
  {s : Bench.Setting U M.bench}
  {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
  {c : s.Tinsel A} {L : Lab ι} {m : Seal.Mode}
  {a : Pan f L m c} {b : Pan f' L m c}
  (j : (pin f U).hedge.Includes (pin f' U).hedge)
  (k : (relief (pin f U).eff).Map (relief (pin f' U).eff))

local notation "F" => pin f U
local notation "F'" => pin f' U
local notation "J" => j.graph.box k

variable
  (d : ((pin f U).venue L m).C ⟶ ((pin f' U).venue L m).C)
  (g : ((pin f U).gen L m).post d.h ≅ ((pin f' U).gen L m).pre (j.graph.box k))
  (v : a.e.action.Move b.e.action (acFunctor d.h))

local notation "γ" => xport j k d g

local notation "Φ" => acFunctor d.h

variable {j k d g v}

open Cross

private lemma seat_turn (h : Copy a b j k d g v) (x t) :
    Turn (lift v (γ x).inv (c.via t)) (γ ((F).plus x t)).inv
      (a.cue.sit x t).hom (b.cue.sit ((J).obj x) t).hom := by
  apply (γ ((F).plus x t)).hom_isIso.cancel_right.mp
  unfold lift
  erw [Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc _ (γ ((F).plus x t)).inv,h.seating,IsoA.inv_hom,
    Mor.seq_aid,← raₐ% b.e.action.map_seq,IsoA.inv_hom,Mor.seq_aid,b.e.action.map_aid,Mor.aid_seq]

lemma Copy.join (h : Copy a b j k d g v) (x t u)
    {o : (F).Open} {o' : (F').Open}
    (pa : a.cue.Steps o) (pb : b.cue.Steps o')
    (e : (F').line L m ((J).map (o.join x t u)) =
      (F').line L m (o'.join ((J).obj x) t u)) :
    Cross v ((F).X L m x) (c.via t) (c.via u) := by
  have id : Turn (γ x).inv (γ x).inv (aid _) (aid _) := by
    rw [Turn,AF.map_aid,Mor.seq_aid,Mor.aid_seq]
  refine test_cross v _ _ (γ x).inv_isIso (trim
    ((id.rise v (c.via.mul t u).hom).seq (seat_turn h _ _)) ?_ ?_)
  · exact ((a.e.action.left _).map_isIso (IsoA.hom_isIso _)).seq (IsoA.hom_isIso _)
  erw [← pa.join,← pb.join,← e]
  exact ((seat_turn h x t).rise v (aid _)).seq ((seat_turn h _ u).seq
    (g.inv.naturality (o.join x t u)).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
