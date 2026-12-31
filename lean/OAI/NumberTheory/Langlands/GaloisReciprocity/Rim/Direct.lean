module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Reel
import OAI.NumberTheory.Langlands.LFieldGroup

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Rim

open ArithmeticIntersections

theorem Proxy.mono {S} {U : Screen S} {f : Fee U} {A} {x : U.Flag A} {κ T B B' : ℝ}
    (h : Proxy f x κ T B) (he : B ≤ B') : Proxy f x κ T B' := by
  obtain ⟨z,h₁,h₂,ht⟩ := h
  exact ⟨z,h₁,h₂,ht.trans (EReal.coe_le_coe he)⟩

theorem trivial_G : Subsingleton (⊥ : GField).G :=
  (Nat.card_eq_one_iff_unique.mp ((⊥ : GField).card_G.trans LField.d_bot)).1

theorem coset_univ (H : GField) : Winding.Coset ⊥ H Set.univ := by
  let := trivial_G
  exact ⟨bot_le, 1, Set.ext (fun _ => iff_of_true trivial (Subsingleton.elim _ _))⟩

/-- Default approximation for one whole band. -/
theorem proxy {K S} {F : Surface K S} (hf : F.SlotLaw)
    {X : Shape K} (hX : X.Regular) {A κ T B} {x : (F.slot X).Flag A}
    (hκ : 0 ≤ κ)
    (pay : (F.fee X).pay (reel ((F.age X).scale κ + x) T) ≤ (B : ℝ)) :
    Proxy (F.fee X) x κ T (B + T*X.energy) := by
  obtain ⟨h₁,h₂⟩ := sandwich hf x hκ
  refine ⟨_, h₁,h₂, ?_⟩
  rw [Fee.toll, hf.fee_total hX, EReal.coe_add]
  exact add_le_add pay le_rfl

end Rim
end OAI.NumberTheory.Langlands.GaloisReciprocity
