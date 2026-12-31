module

import OAI.CategoryTheory.Langlands.TensorUnitCoherence

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement
public import OAI.NumberTheory.Langlands.LatticeModifications.Sew
import OAI.NumberTheory.Langlands.LatticeModifications.Factor

/-!
# Leaking a wage

Extract a wage residual, with payload landing in a given plate, from
an annual pricing with some scalar leakage. Read costs after prefixing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

namespace Tariff

open CategoryTheory.Langlands

theorem leakage {B : Bench} {p : Lamp B} (m : p.Full) {X Y : B.N} (V : p.Cut Y)
    (f : B.Arr X Y) (t : Mor (p.eval Y) (p.eval Y))
    (r : (p.eye.map f).range ≤ V ⊔ t.range) :
    ∃ g : B.Arr X Y, (p.eye.map f - p.eye.map g ≫ₐ t).range ≤ V := by
  have h : (p.eye.map f ≫ₐ V.proj).range ≤ (t ≫ₐ V.proj).range := by
    rw [Mor.range_seq,Mor.range_seq]
    refine (V.proj.push_mono r).trans ?_
    rw [Mor.push_sup,show V.proj.push V = ⊥ by
      exact le_bot_iff.mp (by rw [Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]), bot_sup_eq]
  obtain ⟨k,d⟩ := m.rich.factor_range _ _ h
  obtain ⟨g,rfl⟩ := m.rich.onto k
  refine ⟨g,?_⟩
  erw [← V.ker_proj, Mor.range_le_ker_iff]
  erw [Mor.sub_seq,Mor.seq_assoc,d,sub_self]

private theorem extract_aux {B : Bench} {p : Lamp B} {X Y : B.N}
    {R : Graded B.N Grade} {g h} (e : g = 0) (d : g + h = h)
    (f : Mor (p.eval X) (p.eval (R.v h ⊗ₒ Y))) :
    f.range ≤ (Payload.act p.eye.active f (R.mul d)).range := by
  subst g
  have t : R.unit.hom ▷ₐ (R.v h ⊗ₒ Y) ≫ₐ (tAssoc ..).inv ≫ₐ R.mul d ▷ₐ Y =
      (tLUnit _).hom := by
    apply (tAssoc ..).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc,← tAssoc_nat₁,Mor.seq_assoc,IsoA.hom_inv_seq,
      ← wr_seq,R.lunit,tAssoc_tLUnit]
  let a := p.eval.map (tLUnit X).inv ≫ₐ p.eval.map (R.unit.hom ▷ₐ X)
  refine le_trans ?_ (Mor.range_seq_le a _)
  unfold a Payload.act
  erw [Mor.seq_assoc,← Mor.seq_assoc (p.eval.map (_ ▷ₐ X)),← p.eye.active.wl_natural,
    Mor.seq_assoc _ _ (p.eval.map (_ ≫ₐ _)),← p.eval.map_seq _ (_ ≫ₐ _),t,
    p.eye.active.wl_unit, ← Mor.seq_assoc,← p.eval.map_seq,IsoA.inv_hom,p.eval.map_aid,
    Mor.aid_seq]

open Posture in
theorem writes_stamp {N C : Ac.{0}} [Tensor N] {R : Graded N Grade} {F : AF N C} {A : Active F}
    {x y : Atom N Grade} (t : Ent R A x y) {g h k}
    (a : g = x.g) (c : k = y.g) (e : g+h=k) :
    ∃ f : Mor (F x.aux) (F (R.v h ⊗ₒ y.aux)),
      Writes ⟨a,.refl _⟩ ⟨c,.refl _⟩ f t := by
  subst g k
  have m : h = y.g-x.g := by rw [← e,add_sub_cancel_left]
  subst h
  exact writes_some t

variable {I : Type} {M : Machine I} {i : I} {p : Lamps M}

abbrev box (M : Machine I) (i) := Pkt.unit (M.N i) Grade
abbrev ShotHere (q : Pkt (M.N i) Grade) :=
  Mat (M.R i) (M.bench i).A (box M i) q

def penny : Dial M i (box M i) (fun _ : Unit => ∅) (fun _ => tUnit _) :=
  ⟨.refl _,fun _ => ⟨deg_empty,.refl _⟩⟩

variable {q : Pkt (M.N i) Grade}
variable (q)
abbrev L (j : q.idx) := word (q.term j)
abbrev W (j : q.idx) := (q.term j).aux

abbrev Good := ∀ j : q.idx, deg (L q j) = (q.term j).g
abbrev Dollar (j) := Coin (M.bench i) (M.V i (L q j) ⊗ₒ W q j)

variable {q}

def Entry (d : Good q) (f : ShotHere q) (j) (g : Dollar q j) :=
  (penny.pos ()).Writes ((Dial.basic d).pos j) g (f.at () j)

theorem ink (d : Good q) (f : ShotHere q) (j) :
    ∃ g, Entry d f j g :=
  writes_stamp (f.at () j) deg_empty (d j) (h := deg (L q j)) (by rw [deg_empty, zero_add])

theorem dollar (d : Good q) (g : ∀ j, Dollar q j) :
    ∃ f, ∀ j, Entry d f j (g j) := by
  refine ⟨fun a j => Posture.write _ _ (penny.pos a) ((Dial.basic d).pos j)
    (g j) (by rw [deg_empty, zero_add]), fun j => ⟨by rw [deg_empty, zero_add],rfl⟩⟩

variable (m : (p i).Full) (P : Plate p) (r : q.idx → Slip M i) (t : Scalar (p i).C)

include m in
theorem ink_drip {d : Good q} {f : ShotHere q}
    (h : ((p i).eye.map (M.fire i f)).range ≤ P.packet i q r ⊔ (t.app _).range)
    {j g} (s : Entry d f j g) :
    ((p i).eye.map g).range ≤
      (p i).wr (P.signed i (L q j) (r j)) (W q j) ⊔ (t.app _).range := by
  let b := Dial.basic d
  let c := (b.cord (p i)).proj j
  have eq := penny.cord_cell b (p i) f () j
  unfold Entry at s
  refine (extract_aux deg_empty s.gain _).trans ?_
  have qa : _ =
      Payload.act (p i).eye.active ((p i).eye.map g) ((M.R i).mul s.gain) :=
    eq.trans (by
      unfold Dial.entry
      erw [s.read]
      unfold Payload.act
      erw [(p i).eye.map_seq, (p i).eye.map_wl]
      rfl)
  erw [← qa]
  refine (Mor.range_seq_le ..).trans ?_
  erw [Mor.range_seq]
  refine (c.push_mono h).trans ?_
  erw [Mor.push_sup,← b.cord_cut m.bright]
  dsimp only [c]
  erw [Cable.proj_push, ← Mor.range_seq, ← scalar_nat]
  exact sup_le_sup le_rfl (Mor.range_seq_le ..)

def Drains (d : Good q) (f g : ShotHere q) :=
  ∀ j, ∃ x y, Entry d f j x ∧ Entry d g j y ∧
    ((p i).eye.map x - (p i).eye.map y ≫ₐ t.app _).range ≤
      (p i).wr (P.signed i (L q j) (r j)) (W q j)

include m in
theorem drains (d : Good q) (f : ShotHere q)
    (h : ((p i).eye.map (M.fire i f)).range ≤ P.packet i q r ⊔ (t.app _).range) :
    ∃ g, Drains P r t d f g := by
  choose x s using ink d f
  choose y v using fun j => leakage m _ _ _ (ink_drip m P r t h (s j))
  obtain ⟨g,w⟩ := dollar d y
  exact ⟨g,fun j => ⟨x j,y j,s j,w j,v j⟩⟩

end Tariff

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
