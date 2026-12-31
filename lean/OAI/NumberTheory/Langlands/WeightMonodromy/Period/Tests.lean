module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.CodecTest.Collision
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup

/-!
# Powers and ranks tests

Single tagged family sufficient for probing one coefficient (powers) or one
polynomial (ranks). A pair of realizations is built into `Spread`, but powers only uses
the first.

These are the tests at the interface between:

* Thm A arithmetic reduction / Thm B comparison, consuming the outcomes;
* The period pipeline, producing them (under good-trace and local frame hypotheses).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open NumberField Matrix

variable {E G : Type} [Field E] [NumberField E] [Group G] [TopologicalSpace G]
  {d D : ℕ}

namespace Sheet

variable (S : Sheet E G d)

/-- Evaluation on projected powers. -/
def combine (c : Fin D → 𝓞 E) : BoxMat d S.O :=
  ∑ i, S.codec.int (c i) • S.power i.val

end Sheet

variable (P : Spread)

/-- Ranks: compare dimensions of the image and cokernel of a polynomial acting on
the coinvariants of the two realizations.

* `c`: coefficients (low-to-high; padding allowed).
* `I₁`, `I₂`: rows marking the images in each.
-/
structure RankTest where
  m : ℕ
  le_m : P.d ≤ m
  c : Fin (m + 1) → 𝓞 P.E
  I₁ : Finset (Fin P.d)
  I₂ : Finset (Fin P.d)
  sub₁ : I₁ ⊆ P.first.co
  sub₂ : I₂ ⊆ P.second.co
  fills₁ : P.first.Fills (P.first.combine c) I₁
  fills₂ : P.second.Fills (P.second.combine c) I₂

/-- Rank and nullity of the second are at most those of the first.
Cross-prime, the first must be at the prime we are probing. -/
def RankTest.Outcome {P} (T : RankTest P) : Prop :=
  T.I₂.card ≤ T.I₁.card ∧ (P.second.co \ T.I₂).card ≤ (P.first.co \ T.I₁).card

/-- Powers: probe one coordinate `a`. The `m` early powers span the powers
of Frobenius, with a distinguished coordinate read off by the dual row
`r` (up to a fixed denominator). Padded indices, where the coefficient is
always zero, need not satisfy duality.
-/
structure PowerTest where
  m : ℕ
  le_m : P.d ≤ m
  a : Fin m
  c : ℕ → Fin m → P.first.O
  relation (j) : P.first.power j = ∑ i, c j i • P.first.power i.val
  r : Axis P.d → P.first.O
  dual_a : r ⬝ᵥ (P.first.power a.val).vec ≠ 0
  dual (i : Fin m) (hi : i ≠ a) : r ⬝ᵥ (P.first.power i.val).vec = 0 ∨ ∀ j, c j i = 0

/-- Collision profile on the distinguished coefficient of powers. -/
def PowerTest.Outcome {P} (T : PowerTest P) : Prop :=
  CodecTest.Profile P.first.codec (P.f * P.α) fun j => T.c j T.a

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
