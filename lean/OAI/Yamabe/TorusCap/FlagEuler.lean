module

public import OAI.Yamabe.TorusCap.FlagSide
public import OAI.Yamabe.TorusCap.EulerProblem
import OAI.Yamabe.TorusCap.FlagCombine
public import OAI.Yamabe.TorusCap.DivisorCharacter
public import OAI.Yamabe.Monopole.AdjointPolarization

/-!
The Euler comparison for the subgroup defining the boundary flag.
-/

namespace OAI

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

/-- Euler certificate for the pattern given by `k`, the tuples of four
weights specifying the character of each row in coordinates `e`.

Also records compatibility of the quotient projection with complex
structures: multiplying a raising-root coordinate by i multiplies the
corresponding output coordinate by ±i according to the character weight.
(In particular, with such complex structures on the flag tangent and
output, the relative orientation gives positive sign.) -/
theorem FlagSide.euler
    (side : FlagSide πb inc τ) (σ : SmoothRepresentation H V) (e : V ≃L[ℝ] (s → ℂ))
    (k : s → Fin 4 → ℤ)
    (sparse : ∀ i j : s, j ≠ i → k i j.val.castSucc = 0)
    (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hk : ∀ i : s, (k i i.val.castSucc).natAbs = m)
    (hσ : ∀ h d, τ h = CentralizerGroup.diag ∅ d → ∀ v i,
      e (σ.lin h v) i = (DiagonalTorus.pairing (k i) d : ℂ) * e v i) :
    ∃ d : EulerProblem inc σ (m ^ s.card), ∀ (ξ η : Lie G) (i : s),
      GaugeAlgebra.root (.inl (i, 1)) ((CentralizerGroup.sub s).dLie (πb.dLie η)) =
        Complex.I * GaugeAlgebra.root (.inl (i, 1)) ((CentralizerGroup.sub s).dLie (πb.dLie ξ)) →
      e (d.p η) i =
        (if k i i.val.castSucc < 0 then -Complex.I else Complex.I) * e (d.p ξ) i :=
  FlagComparison.euler side σ e k sparse m hm hk hσ

end Yamabe.TorusCap

end

end OAI

namespace OAI

/-!
Euler comparison for one active character.
-/

public section
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge

namespace Yamabe.TorusCap

variable
    {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {s : Finset (Fin 3)}
    {πb : G →G CentralizerGroup s} {inc : H →G G} {τ : H →G CentralizerGroup ∅}

/-- Euler certificate for one character row with weight of magnitude
1 or 2 on the active factor; compatible with referenceStructure if we use signed i
on the target (sign of this weight). -/
theorem FlagSide.eulerLine
    (side : FlagSide πb inc τ)
    {i : Fin 3} (hs : s = {i})
    {χ : H →G Circle} (k : Fin 4 → ℤ)
    (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hk : (k i.castSucc).natAbs = m)
    (hχ : ∀ h d, τ h = CentralizerGroup.diag ∅ d → χ h = DiagonalTorus.pairing k d) :
    ∃ d : EulerProblem inc (characterRepresentation χ) m, ∀ ξ η : Lie G,
      (CentralizerGroup.sub s).dLie (πb.dLie η) = GaugeAlgebra.referenceStructure ((CentralizerGroup.sub s).dLie (πb.dLie ξ)) →
      d.p η = (if k i.castSucc < 0 then -Complex.I else Complex.I) * d.p ξ := by
  have all (j : s) : j.val = i := by simpa [hs] using j.property
  let : Unique ↥s :=
    ⟨⟨⟨i, by simp [hs]⟩⟩, fun j => Subtype.ext (all j)⟩
  rw [show m = m ^ s.card by simp [hs]]
  refine Exists.elim (side.euler (characterRepresentation χ)
    (ContinuousLinearEquiv.funUnique (↥s) ℝ ℂ).symm (fun _ => k) ?_ m hm ?_ ?_) ?_
  · exact fun _ _ h => (h (Subsingleton.elim _ _)).elim
  · intro j
    rw [all, hk]
  · intro h d hd v j
    simp [hχ h d hd]
  · intro d hd
    refine ⟨d, ?_⟩
    intro ξ η h
    exact hd ξ η ⟨i, by simp [hs]⟩ (by rw [h, GaugeAlgebra.root_referenceStructure]; rfl)

end Yamabe.TorusCap

end

end OAI
