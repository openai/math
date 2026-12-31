module

public import OAI.NumberTheory.Langlands.DoorWindow
public import OAI.NumberTheory.Langlands.Cloud.Widen
import OAI.NumberTheory.Langlands.DoorPay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone

/-!
# Cuts on raw wires pushed down through width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud
open Filter LatticeModifications
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable (A : Cloud) [QLinear A.C]
variable {d e : {x : ℝ // 0 < x}}

abbrev Window (X : A.armor.B.N) (w : {x : ℝ // 0 < x}) :=
  Sb ((A.armor.eye w).eval X)

/-- A wide cut pushes onto a narrow cut. -/
def Shallow (h : d ≤ e) (X : A.armor.B.N) (p : A.Window X e) (q : A.Window X d) : Prop :=
  (A.reduce h X).push p = (A.broaden h).sub q

variable (h : d ≤ e)

open Depths

lemma shallow_of_spread (X : A.armor.B.N) {p : A.Window X e} {q : A.Window X d}
    (eq : (A.W.down h X).push (A.spread e X p) = A.spread d X q) :
    A.Shallow h X p q := by
  apply (Aperture.faithful A.C e).sub_injective
  rw [← (A.broaden_exact h).seq_sub]
  exact ((Aperture.exact A.C e).sub_push (A.reduce h X) p).trans eq

namespace Shallow

lemma top (X) : A.Shallow h X ⊤ ⊤ := by
  rw [Shallow,AF.sub_top,Mor.push_top]
  exact Mor.epic_iff_range.mp (A.reduce_epic h X)

lemma bot (X) : A.Shallow h X ⊥ ⊥ := by
  rw [Shallow,AF.sub_bot,Mor.push_bot]


variable {A h} {X Y : A.armor.B.N}
variable {p : A.Window X e} {q : A.Window X d}

lemma push (s : A.Shallow h X p q) (f : A.armor.B.Arr X Y) :
    A.Shallow h Y (((A.armor.eye e).map f).push p) (((A.armor.eye d).map f).push q) := by
  unfold Shallow at *
  rw [← Mor.seq_push, A.reduce_natural, Mor.seq_push, s, (A.broaden_exact h).sub_push]

lemma range (f : A.armor.B.Arr X Y) :
    A.Shallow h Y ((A.armor.eye e).map f).range ((A.armor.eye d).map f).range := by
  rw [← Mor.push_top,← Mor.push_top]
  exact (top A h X).push _

lemma unique (s : A.Shallow h X p q) {r} (t : A.Shallow h X p r) : q = r :=
  (A.broaden_faithful h).sub_injective (Eq.trans (Eq.symm s) t)

lemma join {ι : Type} (z : Finset ι) {f g} (s : ∀ i, A.Shallow h X (f i) (g i)) :
    A.Shallow h X (z.sup f) (z.sup g) := by
  classical
  induction z using Finset.induction with
  | empty => exact bot ..
  | @insert i _ _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Shallow, Mor.push_sup, (A.broaden_exact h).sub_sup]
    exact congrArg₂ _ (s i) ih


lemma wr (s : A.Shallow h X p q) (E) :
    A.Shallow h (X ⊗ₒ E) ((A.armor.lamp e).wr p E) ((A.armor.lamp d).wr q E) := by
  have ge := (A.armor.lamp_good e).bright
  have gd := (A.armor.lamp_good d).bright
  obtain ⟨f,rfl⟩ := ge.rich.range p
  have q' : q = (((A.armor.lamp d).eye).map f).range := s.unique (range f)
  rw [q', ge.wr_range_map, gd.wr_range_map]
  exact range _

end Shallow

end OAI.NumberTheory.Langlands.Cloud

namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] [QLinear A.C]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {F : TFun A.center.N (FB C)}
  {L : Door A.center F}
  {d e : {x : ℝ // 0 < x}}
  {X : A.center.N}

lemma Pair.spread {p : Sb (win e (F X))} {q} (h : L.Pair e.property p q) (w) :
    A.spread e X ((L.pay w e).showCut p) = q := by
  refine (A.widen_sb e _).symm.trans ?_
  rw [show (L.pay w e).showCut p = _ from L.pay_showCut w e h]
  exact Porthole.Emb.sb_symm ..

lemma On.shallow {p : Sb (win e (F X))} (h : L.On e.property p) (w) (le : d ≤ e) :
    A.Shallow le X ((L.pay w e).showCut p) ((L.pay w d).showCut ((down (F X) le).push p)) := by
  apply A.shallow_of_spread
  rw [h.pair.spread]
  exact ((L.down_push d.property le h.pair).spread _).symm

end OAI.NumberTheory.Langlands.Low.Door
