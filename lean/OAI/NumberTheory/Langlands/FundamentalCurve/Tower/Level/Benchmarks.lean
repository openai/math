module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FarGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Corollary
public import OAI.NumberTheory.Langlands.FundamentalCurve.FarBlock.Block

/-!
# Binary targets

At any level we target `SelectionResult`. At the full level we
target in addition `HorizonResult`. Thus `fc:binary:selection`,
`fc:binary:horizon` (using the full level as in that section of
the paper).

* `CoreScores` is included inter alia to clarify that the depths
  apply to all evaluations.
* `Wires.Denoms.Selection` for (1)–(3) and eligibility & residue
  compatibility. For the division formula see `Wires.Quotient`,
  `Quotient.value` and `Quotient.tensor_value`; `denoms.Laws` makes
  explicit again the fact that off the plateau we have a generic
  isomorphism for a denominator.
* `Wires.Denoms.Horizon` for (4) and `fc:binary:horizon`. In
  particular `Scores.Criterion` has `iff_tests`, `of_dense`,
  `of_ae`. We also have the sufficiency criterion from testing
  normalized image lengths rather than depths.
* `compact_result` in this file: `fc:binary:compact` corollary.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections FarBlock Filter
open scoped Ac


variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    (L : T.Level)

/-- `fc:binary:selection` except (4). -/
structure SelectionResult : Prop where
  scores : L.CoreScores
  contact : L.ground.LambdaRules
  denoms : L.denoms.Laws
  selection : L.denoms.Selection

/-- `fc:binary:horizon` — in fact available for any return germ,
in addition to the triples following `fc:binary:selection`. -/
def HorizonResult : Prop :=
  ∃ _ : L.CompactLaws,
    -- Availability of the shifts (any such choice is allowed).
    Nonempty L.FarChoices ∧
    -- Availability of a germ.
    (∀ b : Ultrafilter ℕ, b.toFilter ≤ atTop →
      ∃ γ : Ultrafilter (ℕ × PPoint B.P), GoodTriple γ ∧ γ.map Prod.fst = b) ∧
    -- The criterion.
    (∀ (d : L.FarChoices) (g : ReturnGerm B.P), L.denoms.Horizon (d.ultra g)) ∧
    -- Spell out also on triples.
    (∀ (d : L.FarChoices) (γ : Ultrafilter (ℕ × PPoint B.P)),
      GoodTriple γ → L.denoms.Horizon (γ.map (fun i => d.far (↑i.1, i.2))))

theorem horizon_result [PNT.PrimeTheorem] [L.CompactLaws]
    (h : ∀ (d : L.FarChoices) (g : ReturnGerm B.P), L.denoms.Horizon (d.ultra g)) :
    L.HorizonResult := by
  refine ⟨inferInstance, inferInstance, fun _ => exists_goodTriple B.P, h, fun d γ k => ?_⟩
  obtain ⟨g, e⟩ := k.returnGerm
  have r := h d g
  rw [FarChoices.ultra, e, Ultrafilter.map_map] at r
  exact r


/-- `fc:binary:compact`. -/
structure CompactResult : Prop where
  zero_of_compact {X Y : B.R.NG} {f : L.Z → L.Z → Mor X Y} :
    L.denoms.Selected f → ∀ C, IsCompact C →
      (∀ x y, x / y ∉ C → f x y = 0) → f = 0
  pre {X Y X' : B.R.NG} {f : L.Z → L.Z → Mor X Y} :
    L.denoms.Selected f →
      ∀ {d : L.Z → L.Z → Mor X' X} {U}, L.denoms.Has U d →
        (∀ x y, d x y ≫ₐ f x y = 0) → f = 0
  post {X Y Y' : B.R.NG} {f : L.Z → L.Z → Mor X Y} :
    L.denoms.Selected f →
      ∀ {d : L.Z → L.Z → Mor Y Y'} {U}, L.denoms.Has U d →
        (∀ x y, f x y ≫ₐ d x y = 0) → f = 0

theorem compact_result [L.arena.Rich] [L.wires.Compactifies] (s : L.SelectionResult) :
    L.CompactResult := by
  have := s.scores
  have := s.denoms
  exact {
    zero_of_compact := fun h _ => s.selection.zero_of_compact h
    pre := fun h => s.selection.pre h
    post := fun h => s.selection.post h
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
