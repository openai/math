module

public import OAI.NumberTheory.Langlands.HilbRep.Flath.FlathMoment
public import OAI.NumberTheory.Langlands.HilbRep.Corner
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.GNS

/-! # Isotypy from the corner method and uniqueness via moments -/

public section
namespace OAI.NumberTheory.Langlands.HilbRep.Flath

open MGL
open scoped InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π σ : HilbDual (AGroup F n)}

theorem isotypic (hc : ∀ v, ∃ e, Corner (atPlace π v) e ∧ e ≠ 0) :
    Isotypic π := by
  intro v
  obtain ⟨e,he,hn⟩ := hc v
  have hu : (atPlace π v).Unitary := π.unitary.comp _ _
  obtain ⟨A,hi⟩ := he.constituent
    (he.finiteCompression_factor (isFactor_single v) π.irred π.unitary) hu hn
  have h : π.rep.Contains (single v) A.rep := ⟨A.emb,A.intertwines_emb⟩
  have hloc : π.rep.Contains (single v) (π.loc v).rep :=
    Classical.epsilon_spec (p := fun τ : HilbDual _ => π.rep.Contains (single v) τ.rep)
      ⟨_, h.of_right_iso (isIso_rep_mkDual (A.unitary hu) hi)⟩
  exact hloc.isotypic _ (isFactor_single v) π.irred π.unitary (π.loc v).unitary

theorem unique [HasSphericalLine] (hp : Isotypic π) (hs : Isotypic σ)
    (he : π.loc = σ.loc) : π = σ := by
  obtain ⟨u,hu⟩ := exists_preferred π.loc
  obtain ⟨-,x,hx,hc⟩ := moment hp hu
  have h : ∀ u', Preferred π.loc u' → ∃ y : σ.rep,
      ‖y‖ = 1 ∧ ∀ g, ⟪y,σ.rep.ρ g y⟫_ℂ = factCoeff π.loc u' g := by
    rw [he]
    exact fun _ hu => (moment hs hu).2
  obtain ⟨y,-,hy⟩ := h u hu
  exact HilbDual.eq_of_isIso (isIso_of_coeff π.unitary σ.unitary π.irred σ.irred
    (norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)) (fun g => (hc g).trans (hy g).symm))

end OAI.NumberTheory.Langlands.HilbRep.Flath
