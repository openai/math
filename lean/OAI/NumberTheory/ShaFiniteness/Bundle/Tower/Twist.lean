module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Motion

/-! Twisting cuts and maps. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.Stage.Motion

open Obj

variable {H : Stage} (M : H.Motion) {X Y : H.Obj} (s : ℝ)

def twistCut (U : X.Cut) : (M.twist s X).Cut :=
  ⟨U.sg, (M.tw_adm ..).mpr U.adm⟩

def untwistCut (U : (M.twist s X).Cut) : X.Cut :=
  ⟨U.sg, (M.tw_adm ..).mp U.adm⟩

def twistMap (f : X ⟶ₒ Y) : M.twist s X ⟶ₒ M.twist s Y :=
  ⟨f, as_src.mp ((M.push s Y).pre f.isHom)⟩

@[simp] theorem mem_twistCut {U : X.Cut} {a} : a ∈ M.twistCut s U ↔ a ∈ U := Iff.rfl
@[simp] theorem mem_untwistCut {U : (M.twist s X).Cut} {a} :
    a ∈ M.untwistCut s U ↔ a ∈ U := Iff.rfl

theorem twistMap_apply (f : X ⟶ₒ Y) (a) : M.twistMap s f a = f a := rfl

theorem range_twistMap (f : X ⟶ₒ Y) :
    (M.twistMap s f).range = M.twistCut s f.range := rfl

@[simp] theorem len_twistCut (U : X.Cut) :
    len (M.twistCut s U) = len U := by
  have := Hom.len_map_of_injective (f := M.twistMap s U.incl) U.incl_injective ⊤
  simpa [range_twistMap] using this

end OAI.NumberTheory.ShaFiniteness.Stage.Motion
