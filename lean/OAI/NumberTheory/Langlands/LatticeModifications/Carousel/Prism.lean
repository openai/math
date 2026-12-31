module

public import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Shine
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Upstairs

/-!
# Prism between the two gates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Supply KH

set_option autoImplicit false


/-- From gate 3 to gate 2 at the records station. -/
theorem Carousel.prism {I : Type} {U : UFrame I} {S : Theme I} {g : Face} {d : Deck U}
    {m : S.Records} {x A n} (eqkit : m.kit =ᶠ[U.f] d.kit) (h : Tier d g 3 x A n) :
    PIT.OrdMark (Podium.stand 0 m U g) x A n where
  white := h.white
  width := ⟨h.width.supports, h.width.current, h.width.le, h.width.upper⟩
  allowed := ⟨(eqkit.and h.allowed.valid).mono fun i he => by
    change A i ⊆ (m.kit i).tokens
    rw [he.1]; exact he.2, h.allowed.fits⟩
  marked := (eqkit.and h.marked).mono fun i he => by
    change (m.kit i).Marked (A i) (n i) ∧ _
    rw [he.1]; exact he.2
  gate := h.gate.mono fun _ hi hne => (show 2 ≤ 3 by decide).trans (hi hne)
  trim := h.trim
  plain := h.plain

end OAI.NumberTheory.Langlands.LatticeModifications
