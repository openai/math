module

public import OAI.Yamabe.TorusCap.FlagSide
public import OAI.Yamabe.TorusCap.EulerProblem
import OAI.Yamabe.TorusCap.FlagCombine
public import OAI.Yamabe.TorusCap.DivisorCharacter

namespace OAI

/-!
# Euler coefficient for the boundary flag

For an exterior group comparison whose quotient is the product of flags from
some active factors, and a stabilizing equation with one character per active
factor, get an Euler certificate of power-of-weight multiplicity. We treat
weights with magnitude m = 1 or 2 on their own factor, zero on other active
factors. This covers root rows (m = 2), and at one-wall matter jumps also
the extreme matter row.
-/

set_option autoImplicit false

public section
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge

namespace Yamabe.TorusCap

variable
    {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {s : Finset (Fin 3)}
    {πb : G →G CentralizerGroup s} {inc : H →G G} {τ : H →G CentralizerGroup ∅}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem FlagSide.euler
    (side : FlagSide πb inc τ) (σ : SmoothRepresentation H V) (e : V ≃L[ℝ] (s → ℂ))
    (k : s → Fin 4 → ℤ)
    (sparse : ∀ i j : s, j ≠ i → k i j.val.castSucc = 0)
    (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hk : ∀ i : s, (k i i.val.castSucc).natAbs = m)
    (hσ : ∀ h d, τ h = CentralizerGroup.diag ∅ d → ∀ v i,
      e (σ.lin h v) i = (DiagonalTorus.pairing (k i) d : ℂ) * e v i) :
    Nonempty (EulerProblem inc σ (m ^ s.card)) :=
  FlagComparison.euler side σ e k sparse m hm hk hσ

end Yamabe.TorusCap

end
end OAI

namespace OAI

set_option autoImplicit false

public section
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge

namespace Yamabe.TorusCap

variable
    {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {s : Finset (Fin 3)}
    {πb : G →G CentralizerGroup s} {inc : H →G G} {τ : H →G CentralizerGroup ∅}

/-- Euler comparison for one character row. -/
theorem FlagSide.eulerLine
    (side : FlagSide πb inc τ)
    {i : Fin 3} (hs : s = {i})
    {χ : H →G Circle} (k : Fin 4 → ℤ)
    (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hk : (k i.castSucc).natAbs = m)
    (hχ : ∀ h d, τ h = CentralizerGroup.diag ∅ d → χ h = DiagonalTorus.pairing k d) :
    Nonempty (EulerProblem inc (characterRepresentation χ) m) := by
  have all (j : s) : j.val = i := by simpa [hs] using j.property
  let : Unique ↥s :=
    ⟨⟨⟨i, by simp [hs]⟩⟩, fun j => Subtype.ext (all j)⟩
  rw [show m = m ^ s.card by simp [hs]]
  refine side.euler _ (ContinuousLinearEquiv.funUnique (↥s) ℝ ℂ).symm (fun _ => k) ?_ m hm ?_ ?_
  · exact fun _ _ h => (h (Subsingleton.elim _ _)).elim
  · intro j
    rw [all, hk]
  · intro h d hd v j
    simp [hχ h d hd]

end Yamabe.TorusCap

end

end OAI
