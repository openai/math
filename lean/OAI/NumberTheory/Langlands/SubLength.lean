module

public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# PP length from an exact-on-subobjects function

Supports partial lengths (additivity needed only on wire subobjects) and signed functions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u
variable {C D : Ac.{u}} [Abel D]

namespace Mor

theorem shortRestrict {X Y : D} (f : Mor X Y) (S : Sb X) :
    ShortExactA
      (Sb.ofLE (show S ⊓ f.ker ≤ S from inf_le_left))
      ((sends_iff_push.mpr (le_refl (f.push S))).restrict) where
  monic := Sb.ofLE_monic _
  epic y := by
    obtain ⟨x, hx, ex⟩ := (f.push S).incl_mem y
    obtain ⟨z, rfl⟩ := Sb.mem_iff.mp hx
    exact ⟨z, (f.push S).incl_monic (by rw [Sends.restrict_incl_apply, ex])⟩
  exact y := by
    rw [← (f.push S).incl_monic.eq_zero, Sends.restrict_incl_apply]
    constructor
    · intro h
      obtain ⟨x,hx⟩ := Sb.mem_iff.mp (show S.incl y ∈ S ⊓ f.ker from ⟨S.incl_mem y, h⟩)
      exact ⟨x, S.incl_monic (by rw [← seq_apply, Sb.ofLE_incl, hx])⟩
    · rintro ⟨x,rfl⟩
      rw [← seq_apply (Sb.ofLE _) S.incl, Sb.ofLE_incl]
      exact ((S ⊓ f.ker).incl_mem x).2

end Mor

namespace AF

variable (F : AF C D)
variable {G : Type} [AddCommGroup G]

def SubAdd (L : D → G) : Prop :=
  ∀ {X} (S : Sb (F X)) {Y Z} {i : Mor Y S.obj} {p : Mor S.obj Z},
    ShortExactA i p → L S.obj = L Y + L Z

noncomputable def subLength (L : D → G) (h : F.SubAdd L) : F.pp.toRawPP.Length G where
  val S := L (Sb.obj S)
  bot {X} := by
    have e := h ⊥ ((aid (F X)).shortRestrict ⊥)
    rw [bot_inf_eq, Mor.push_bot] at e
    change L (⊥ : Sb (F X)).obj = 0
    simpa using e
  add {X Y} f S := by
    change Sb (F X) at S
    change L S.obj = L (S ⊓ (F.map f).pull ⊥).obj + L ((F.map f).push S).obj
    rw [Mor.pull_bot]
    exact h _ ((F.map f).shortRestrict _)

end AF

end OAI.NumberTheory.Langlands
