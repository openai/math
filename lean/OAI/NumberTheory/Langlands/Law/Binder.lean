module

public import OAI.NumberTheory.Langlands.Law.Spin

/-!
# PP conditions in cospan form
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
variable {C D A : Ac.{0}}

/-- A PP condition on x. -/
structure Binder (x : C) where
  dst : C
  aux : C
  leg : Mor x dst
  var : Mor aux dst

namespace Binder

open CategoryTheory.Langlands

variable {x y : C} (V : Binder x)

def map (j : AF C D) : Binder (j x) :=
  ⟨_,_,j.map V.leg,j.map V.var⟩

def pull (f : Mor y x) : Binder y :=
  ⟨_,_,f ≫ₐ V.leg,V.var⟩

variable [Abel A]

def cut (F : AF C A) : Sb (F x) :=
  (F.map V.leg).pull (F.map V.var).range

theorem map_cut (j : AF C D) (F : AF D A) : (V.map j).cut F = V.cut (j.seq F) :=
  rfl

theorem pull_cut (f : Mor y x) (F : AF C A) :
    (V.pull f).cut F = (F.map f).pull (V.cut F) := by
  unfold pull cut
  dsimp only
  rw [F.map_seq,Mor.seq_pull]

variable [Tensor A] {a b : A}

abbrev on (V : Binder (packet x a)) (F : AF C A) : Sb (F x ⊗ₒ a) :=
  V.cut (spin F)

variable (V' : Binder (packet x a))

def pullWire (g : Mor b a) : Binder (packet x b) :=
  V'.pull ((BoxAc.box C A).map (aid x) g)

theorem pullWire_on (g : Mor b a) (F : AF C A) :
    (V'.pullWire g).on F = (F x ◁ₐ g).pull (V'.on F) := by
  rw [on,pullWire,pull_cut]
  change (F.map (aid x) ⊗ₐ g).pull (V'.on F) = _
  rw [F.map_aid]

end Binder

variable [Tensor A] [Abel A]

def Pass (F G : AF C A) {x : C} {k : A}
    (p : Mor k (F x)) (q : Mor (G x) k) : Prop :=
  ∀ {a} (V : Binder (packet x a)),
    (p ▷ₐ a).pull (V.on F) ≤ (q ▷ₐ a).push (V.on G)

end OAI.NumberTheory.Langlands.Law
