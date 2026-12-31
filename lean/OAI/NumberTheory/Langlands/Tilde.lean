module

public import OAI.NumberTheory.Langlands.RS.Integral
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker
import OAI.NumberTheory.Langlands.MGL.Diagram

/-!
# Dual Whittaker function
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands
open MGL

variable {K : Type} [CommRing K] {n : ℕ}

lemma RS.tilde_involution (W : MGL n K → ℂ) : RS.tilde (RS.tilde W) = W := by
  funext g
  unfold RS.tilde
  rw [map_mul, contragredient_long, contragredient_contragredient,
    ← mul_assoc, long_mul_long, one_mul]

variable [TopologicalSpace K] {ψ : AddCharacter K} {W : MGL n K → ℂ}

lemma AddCharacter.IsWhittaker.tilde (h : ψ.IsWhittaker W) :
    ψ⁻¹.IsWhittaker (RS.tilde W) := by
  intro u g
  unfold RS.tilde
  rw [map_mul, ← mul_assoc, long_mul_contragredient, mul_assoc,
    h.eq ((diagram_mem_unip u.val).mpr u.property), simpleSum_diagram u.property]
  simp [AddCharacter.whit_apply]

end OAI.NumberTheory.Langlands
