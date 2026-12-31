module

public import OAI.NumberTheory.Langlands.Noise.API
public import OAI.NumberTheory.Langlands.EN.Fee

/-!
# Scalar price package

See Paper 8 u-markers and u-calibration. We work in raw state units;
per unit `speed^2` is the scalar price. Target is `ScalarPrices`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open ArithmeticGeometry.Langlands

open EN Lab _root_.Filter

/-- Shear by a signal function. -/
abbrev signal {α β : Type} [Finite α] [Finite β] [Nonempty α] [AddCommGroup β]
    (f : α → β) :
    Gate ((ofFinite α).prod (ofFinite β)) ((ofFinite α).prod (ofFinite β)) :=
  shear (.ofFinite β) ⟨f, trivial⟩

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Prices of scalar pulses and initial price estimate for extra denominators. -/
structure Palette.GoodFee {S : Setup E K} {k D} (P : Palette S k D) : Prop where
  pulse {G} (hG : Physical G) {i j} (hi : Level k i) (hj : Level k j)
      {z f} (hf : P.Arrow i j z f) (hz : ‖z‖ ≤ 3)
      {a s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ Real.log k) (hs : 0 ≤ s) :
    fee (signal f) (P.scalar G i (-a)) (warm (P.scalar G j 0) (-s)) ≤
      speed G K k ^ 2 *
        (Real.exp (-2*(s+a)) * ‖z‖^2/2 + (k : ℝ) ^ (-0.005 : ℝ) / (1+s))
  extra {G} (hG : Physical G)
      {i j} (hi : Level k i) (hj : Level k j) (hij : i < j)
      {a : ℕ} (ha : 0 < a) (ha' : (a : ℝ) ≤ Real.exp ((k : ℝ) ^ (0.03 : ℝ)))
      {c} (hc : Coeff S k (a * D) c) (hz : ‖S.σ c‖ ≤ 3) :
    fee (signal (Word.red k (S.τ c) * ·)) (P.scalar G i 0) (P.scalar G j 0) ≤
      speed G K k ^ 2 * (k : ℝ) ^ (0.55 : ℝ)

class ScalarPrices : Prop where
  eventually_goodFee {E K : Type} [Field E] [NumberField E]
      [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] (S : Setup E K) :
    ∀ᶠ k in atTop, ∀ D, Den k D → (palette S k D).GoodFee

export ScalarPrices (eventually_goodFee)

end OAI.NumberTheory.Langlands.Noise
