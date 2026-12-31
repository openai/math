module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Wing

/-! # Preserving the generator family at fixed width -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {W : Wing (net x U F m) (net y V F n)}
variable {α : house x U F m ⟶ house y V F n}

/-- Takes yaw-zero seeds to yaw-zero seeds at the same width. No assertion on arrows. -/
def Home (α : house x U F m ⟶ house y V F n) : Prop :=
  ∀ v : (net x U F m).Obj, ∃ w : (net y V F n).Obj,
    v.val.width = w.val.width ∧
      Nonempty (α.h.obj ((pos x U F m).obj v) ≅ (pos y V F n).obj w)

open Cache

lemma fixture_width {G : Graph} {u : G.Map (net x U F m)}
    (h : Fixture _ (pos x U F m) u) (v) :
    ∃ w, v.val.width = (u.obj w).val.width ∧
      Nonempty ((pos x U F m).obj v ≅ (pos x U F m).obj (u.obj w)) := by
  obtain ⟨w,r⟩ := h.zigzag v
  use w
  generalize u.obj w = v' at *
  induction r with
  | rel a b e =>
    obtain ⟨e,i,v,_⟩ := e
    exact ⟨v,⟨asIso ((pos x U F m).map e)⟩⟩
  | refl => exact ⟨rfl,⟨Iso.refl _⟩⟩
  | symm _ _ _ i => exact ⟨i.1.symm,⟨i.2.some.symm⟩⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1,⟨i.2.some ≪≫ j.2.some⟩⟩

lemma Crosses.home (w : Crosses α W) : Home α := by
  intro v
  obtain ⟨i,h,⟨p⟩⟩ := fixture_width w.fixture v
  exact ⟨W.right i,h.trans (w.width i),⟨α.h.mapIso p ≪≫ w.carries.some.iso i⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
