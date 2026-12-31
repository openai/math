module

public import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.UOpsCharacter

/-! Pole multiplicity under pullback. -/

public section

namespace OAI.NumberTheory.Langlands.UDual

open Function

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

lemma eq_comp {π : G →ₜ* H} (hs : Surjective π) {ρ : UDual G} {σ : UDual H}
    (e : ∀ g, ρ.char g = σ.char (π g)) :
    ρ = σ.comp π hs :=
  char_injective (by ext g : 1; rw [e, char_comp])

lemma homDim_comp (σ : UDual H) (π : G →ₜ* H) (hs : Surjective π) :
    (1 : FRep ℂ G).homDim (σ.comp π hs).rep = (1 : FRep ℂ H).homDim σ.rep :=
  ((FRep.Iso.refl _).homDim (σ.rep_comp π hs)).trans
    ((1 : FRep ℂ H).homDim_comp σ.rep (f := π.toMonoidHom) hs)

end OAI.NumberTheory.Langlands.UDual
