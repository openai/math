module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Pad
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Targets

/-!
# Focusing shots and lift costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open FundamentalCurve

open scoped Ac
open ED ArithmeticIntersections Arith Scope
variable [Division]
  {C : Ac.{0}} [Tensor C] {U S : Scope C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {R R₁ R₂ : Arith} {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}
  {d : ℕ} {X Y : C}

open Filter Topology
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev grows : Filter (ℕ × ℕ) := atTop.curry atTop

structure Focus (π : Iris R) (Q : QuatStr H) (s : ℕ → Shoot k₀ P d)
    (z : Stamp d → H) (B : ℕ) : Prop where
  lit (i) : (s i).Lit
  acc : Accurate Q (fun i => π (s i).a.A) z
  exp : ∃ l, Tendsto (fun p => exposure (s p.1).a.A p.2 / p.2^2) grows (𝓝 l)
  ghost : Tendsto (fun p => flare (s p.1).a.A (span B p.2) p.2 / p.2^2) grows (𝓝 0)

variable {π : Iris R} {x : Port P P₁} {y : Port P P₂} {Q : QuatStr H}
  {s t : ℕ → Shoot k₀ P d} {z z' : Stamp d → H} {B : ℕ}

lemma Focus.blur (hs : Focus π Q s z B) (ht : Focus π Q t z' B) :
    Tendsto (fun p => blur (s p.1).a.A (t p.1).a.A (span B p.2) p.2 / p.2^4) grows (𝓝 0) := by
  have h := (hs.ghost.mul ht.exp.choose_spec).add (hs.exp.choose_spec.mul ht.ghost)
  rw [zero_mul, mul_zero, zero_add] at h
  refine h.congr (fun p => ?_)
  simp only [Jet.blur, add_div, div_mul_div_comm, ← pow_add]

theorem expensive [Forms.Points k] [Forms.Points.FramesAPI k]
    (h : Flashes k₀ π x y) {X Y : Bool → Fin d → H} {u v : H}
    (hs : Focus π Q s (stamp X u) B) (ht : Focus π Q t (stamp Y v) B)
    (p : Dial) (hB : 0 < B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {c}, Touch (s i) (t i) x y c →
      (cash fun b r => reading p Q u v (X b r) (Y b r)) ≤ (B : ℝ)^2 * c + ε := by
  filter_upwards [eventually_pays_bound p _ _ B ε he (hs.acc.tendsto_signed ht.acc p)
    (fun i n => blur (s i).a.A (t i).a.A (span B n) n) (hs.blur ht)]
    with i hi c hc
  obtain ⟨f, I, hf, e, r⟩ := h _ _ (hs.lit i) (ht.lit i) hc B hB
  exact hi f hf I e c r

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
