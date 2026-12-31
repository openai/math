module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Jack

/-!
# Powers on the depot
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open scoped Ac
open Depths
universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : Aerial C}

variable (P : Depot I) (v : Viewport U)

namespace Cord
variable {v} {a : X.Watt} (x y : Cord v a)

def Linked (i) (f : Mor (x.src i) (y.src i)) (g : Mor (x.tgt i) (y.tgt i)) :=
  g ≫ₐ (y.link i).inv = (x.link i).inv ≫ₐ f ▷ₐ _

lemma linked_tau (i) (t) : x.Linked x i (tau t _) (tau t _) := by
  rw [Linked, ← tau_tensor_right, tau_nat]

end Cord

open Diagonal

lemma linked_incl (a : X.Watt) (i) (r : P.racks i) :
    (a.line v).Linked (P.cord v a) i (incl _ r) (incl _ r) := by
  simp [Cord.Linked, Aerial.Watt.line, Depot.cord, incl]
  rfl

lemma linked_bill (a : X.Watt) (i) (t : P.racks i → ℝ) :
    (P.cord v a).Linked (a.line v) i (bill _ t) (bill _ t) := by
  unfold Cord.Linked
  apply bipro.ext_out
  intro r
  change incl _ r ≫ₐ _ = incl _ r ≫ₐ _
  erw [← Mor.seq_assoc, incl_bill,
    ← Mor.seq_assoc (incl ..), linked_incl P v a i r, Mor.seq_assoc,
    ← tMap_seq, incl_bill, Mor.seq_aid]
  exact (a.line v).linked_tau _ _

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

namespace Cord
variable {v} {a : X.Watt} {x y : Cord v a}

lemma Linked.star {i f g} (h : x.Linked y i f g) :
    g ≫ₐ y.jack i = x.jack i ≫ₐ f ▷ₛ _ := by
  rw [jack, jack, ← Mor.seq_assoc, h, Mor.seq_assoc, Mor.seq_assoc,
    winComp_nat (x.killed _) (killed_win ..) (y.killed _) (killed_win ..)]

lemma Linked.pull {i f g} (h : x.Linked y i f g) (p) :
    x.pulse i (f.pull p) = g.pull (y.pulse i p) := by
  rw [← jack_pull, ← jack_pull, ← Mor.seq_pull, h.star, Mor.seq_pull,
    (starLeft _).sub_pull]
  rfl

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] in
lemma Linked.push {i f g} (h : x.Linked y i f g) (p) :
    y.pulse i (f.push p) = g.push (x.pulse i p) := by
  rw [pulse, speaker_push, pulse, ← Mor.seq_push, ← Mor.seq_push]
  congr 1
  rw [← (x.link i).inv_isIso.cancel_left, ← Mor.seq_assoc, ← h, Mor.seq_assoc]
  simp

end Cord

lemma depot_plugged (s : Aerial.Sends X Y Z) (a : X.Watt) (b : Y.Watt) (c : Z.Watt)
    (feed : a.gain.Feeds b.gain c.gain) (i) :
    (P.cord v a).Plugged (P.cord v b) (P.cord v c) feed i
      (P.arrow v s i) (P.arrow v (s.watt a b c feed) i) := by
  unfold Cord.Plugged Depot.arrow
  apply bipro.ext_out
  intro r
  change incl _ r ≫ₐ _ = incl _ r ≫ₐ _
  erw [← Mor.seq_assoc, incl_arrow, Mor.seq_assoc, ← sMap_seq,
    (linked_incl P v a i r).star, (linked_incl P v b i r).star,
    sMap_seq, ← Mor.seq_assoc, line_plugged v s a b c feed i,
    ← Mor.seq_assoc (incl ..), (linked_incl P v c i r).star, Mor.seq_assoc,
    Mor.seq_assoc (_ ⋆ₐ _), swap_nat, sMap_aid,
    ← Mor.seq_assoc (_ ⋆ₐ _), ← sMap_seq, Mor.seq_aid,
    Mor.seq_assoc ((c.line v).jack i), ← Mor.seq_assoc (incl .. ⋆ₐ _),
    ← sMap_seq, Mor.aid_seq, incl_arrow]
  rfl

variable [∀ i, Subsingleton (Eval (C i))] [Serre.Available.{u}]

namespace Cord

variable {v} {a : X.Watt} (x y : Cord v a)
  (f : ∀ i, Mor (x.src i) (y.src i)) (g : ∀ i, Mor (x.tgt i) (y.tgt i))

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] in
lemma carry_push (h : ∀ i, x.Linked y i (f i) (g i)) (p) :
    y.play (((X.sound v).map f).push p) =
      ((a.target.sound v).map g).push (x.play p) := by
  obtain ⟨r, rfl⟩ := (X.sound v).sub_surjective p
  rw [← Sound.sub_push, play_sub, play_sub, ← Sound.sub_push]
  exact congrArg _ (funext fun i => (h i).push _)

lemma carry_pull (h : ∀ i, x.Linked y i (f i) (g i)) (p) :
    x.play (((X.sound v).map f).pull p) =
      ((a.target.sound v).map g).pull (y.play p) := by
  obtain ⟨r, rfl⟩ := (X.sound v).sub_surjective p
  rw [← Sound.sub_pull, play_sub, play_sub, ← Sound.sub_pull]
  exact congrArg _ (funext fun i => (h i).pull _)

end Cord

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] in
lemma play_bill (t : P.Table) (a : X.Watt) (p) :
    a.play v ((t.bill v X).push p) =
      (t.bill v a.target).push ((P.cord v a).play p) :=
  Cord.carry_push _ _ _ _ (fun i => linked_bill P v a i (t.rate v i)) _

variable (s : Aerial.Sends X Y Z) (a : X.Watt) (b : Y.Watt) (c : Z.Watt)
  (feed : a.gain.Feeds b.gain c.gain)

lemma line_power {x y z} (h : (s.split v).Test x y z) :
    ((s.watt a b c feed).split v).Test (a.play v x) (b.play v y) (c.play v z) := by
  obtain ⟨p, q, r, rfl, rfl, rfl, ht⟩ := Sound.test_lift _ _ _ _ h
  rw [a.play_sub, b.play_sub, c.play_sub]
  exact Sound.test_sub _ _ _ _ (.of_forall fun i =>
    (line_plugged v s a b c feed i).rel (ht i))

lemma depot_power {x y z} (h : (P.split v s).Test x y z) :
    (P.split v (s.watt a b c feed)).Test
      ((P.cord v a).play x) ((P.cord v b).play y) ((P.cord v c).play z) := by
  obtain ⟨p, q, r, rfl, rfl, rfl, ht⟩ := Sound.test_lift _ _ _ _ h
  erw [Cord.play_sub, Cord.play_sub, Cord.play_sub]
  exact Sound.test_sub _ _ _ _ (.of_forall fun i =>
    (depot_plugged P v s a b c feed i).rel (ht i))

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
