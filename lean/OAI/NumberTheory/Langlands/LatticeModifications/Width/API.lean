module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Positive deconvolution: the finite width kit

For Paper 4, `compression` (esp. comp:width, comp:matching and comp:local).

We use positive deconvolution also as the Haar uniformity criterion. Try
`peel` with a uniform grid in a small fundamental cell; there is a
positive width law which contains this independent summand. It continues
to have this property even *after* peeling off other small summands
(within a budget). To narrow widths, we can arrange that the narrowing
factor is small compared even with the normalized amplitude cutoff of
the narrower sample. Then peel off the desired finite narrower sample
itself. Thus we don't need a Fourier support theorem or deconvolution of
continuous laws by each other in this API.

All objects and guarantees here are in terms of samples with finite
uniform labels. The `twice` lemma is the permutation step of comp:twice.
We don't require sampling a particular rounding (and take the sampling
error small compared with the coarse mesh). The output has an exceptional
integer carry; we give probability and first moment bounds rather than
state the resulting entropy estimate here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped BigOperators
open Real (exp)
open Classical in

/-- A supply of samples in `ι → ℝ`, normalized width 1, with positive
deconvolution guarantees. The dimension-dependent constant is `C`.

For each abstract pad (`Law r`) we can sample it on finite labels with
arbitrary accuracy, and different samplings are close for earthmoving.
Pads are indexed by the deconvolution expense `r` so far (total budget 1).
Starting at a base pad, we can peel off small finite summands at will.
Often the user needs to peel only once (then only base laws matter).

`Sample` itself doesn't ask for a choice of Fintype instance on its
label. -/
structure Width (ι : Type) [Fintype ι] where
  C : ℝ
  one_le : 1 ≤ C
  Law : ℝ → Type
  base : Law 0
  /-- Sampling of a law within given mean error. -/
  Sample {r : ℝ} : Law r → {V : Type} → (V → ι → ℝ) → ℝ → Prop
  /-- Sample within exp(-L), using O(L) log label size. -/
  exists_sample {r : ℝ} (μ : Law r) (V : Type) [Finite V] {L : ℝ}
    (hL : 1 ≤ L) (big : exp (C * L) ≤ Nat.card V) :
    ∃ v : V → ι → ℝ, Sample μ v (exp (-L)) ∧ ∀ i, ‖v i‖ ≤ C * L ^ 2

  mono {r : ℝ} {μ : Law r} {V : Type} {v : V → ι → ℝ} {δ ε : ℝ} :
    Sample μ v δ → δ ≤ ε → Sample μ v ε
  nonneg {r : ℝ} {μ : Law r} {V : Type} {v : V → ι → ℝ} {δ : ℝ} :
    Sample μ v δ → 0 ≤ δ
  equiv {r : ℝ} {μ : Law r} {V V' : Type} {v : V → ι → ℝ} {δ : ℝ}
    (h : Sample μ v δ) (e : V' ≃ V) : Sample μ (v ∘ e) δ
  pad {r : ℝ} {μ : Law r} {V : Type} {v : V → ι → ℝ} {δ : ℝ}
    (h : Sample μ v δ) (P : Type) [Finite P] [Nonempty P] :
    Sample μ (fun i : V × P => v i.1) δ
  change {r : ℝ} {μ : Law r} {V : Type} [Fintype V]
    {v v' : V → ι → ℝ} {δ ε : ℝ} (h : Sample μ v δ)
    (small : 𝔼 i, ‖v i - v' i‖ ≤ ε) : Sample μ v' (δ + ε)
  mean_le {r : ℝ} {μ : Law r} {V : Type} [Fintype V] {v : V → ι → ℝ} {δ : ℝ}
    (h : Sample μ v δ) : 𝔼 i, ‖v i‖ ≤ C + δ

  /-- Match samplings of the same law. -/
  perm {r : ℝ} {μ : Law r} {V W : Type} [Fintype V]
    {v : V → ι → ℝ} {w : W → ι → ℝ} {δ ε : ℝ}
    (hv : Sample μ v δ) (hw : Sample μ w ε)
    (sizes : Nat.card V = Nat.card W) :
    ∃ e : V ≃ W, 𝔼 i, ‖v i - w (e i)‖ ≤ δ + ε

  /-- Peeling criterion allowing a rare large shift. -/
  peel_rare {r : ℝ} (μ : Law r) {V : Type} [Fintype V] [Nonempty V]
    (u : V → ι → ℝ) {s : ℝ} (hrs : r + s ≤ 1)
    (small : 𝔼 i, (C * ‖u i‖ * exp (C * ‖u i‖ - 1)) ≤ s) :
    ∃ ρ : Law (r + s), ∀ {W : Type} {w : W → ι → ℝ} {δ : ℝ},
      Sample ρ w δ → Sample μ (fun i : V × W => u i.1 + w i.2) δ
  spent {r : ℝ} (μ : Law r) : 0 ≤ r ∧ r ≤ 1

  /-- Truncated matching to a translate (comp:local). -/
  translate {r : ℝ} {μ : Law r} {V : Type} [Fintype V]
    {v : V → ι → ℝ} {δ : ℝ} (hv : Sample μ v δ) (z : ι → ℝ) {σ : ℝ}
    (pos : 0 < σ) :
    ∃ e : V ≃ V, 𝔼 i, min 1 (‖v i + z - v (e i)‖ / σ) ≤ C * ‖z‖ + 2 * δ / σ

  /-- Match a fine sample to a coarse one plus noise; the error splits as
  a rare coarse-grid correction plus a fine-scale remainder.
  Here `z` is a fixed noise point on scale `b`; we match to the coarse
  sample plus an independent refinement of `z` from mesh `τ` to mesh `g`.
  (Pad the coarse sample beforehand for size compatibility.) -/
  twice {r : ℝ} {μ : Law r} {V W : Type} [Fintype V]
    {v : V → ι → ℝ} {w : W → ι → ℝ} {b τ g : ℝ}
    (hv : Sample μ v g) (hw : Sample μ w (τ * b))
    (ht : 0 < τ) (htb : τ ≤ b) (hb : b ≤ 1)
    (hrs : r + C * τ ≤ 1)
    (hg : 0 < g) (hgt : g ≤ τ * b)
    {n : ℕ} (hn : τ = g * n)
    (sizes : Nat.card V = Nat.card (W × (ι → Fin n)))
    (z : ι → ℝ) (hz : ‖z‖ ≤ b) :
    ∃ (e : V ≃ W × (ι → Fin n)) (J : V → ι → ℤ),
      (𝔼 i, ‖v i -
        (w (e i).1 + (z + fun k => g * ((e i).2 k).val) + fun k => τ * J i k)‖ ≤ C * g) ∧
      (𝔼 i, (if J i = 0 then 0 else 1) ≤ C * b) ∧
      τ * (𝔼 i, ‖J i‖) ≤ C

namespace Width

variable {ι : Type} [Fintype ι] (D : Width ι)

/-- Sample the base width. -/
abbrev Fine {V : Type} (v : V → ι → ℝ) (δ : ℝ) : Prop :=
  D.Sample D.base v δ

lemma C_pos : 0 < D.C := zero_lt_one.trans_le D.one_le

/-- Peel off an independent small summand. -/
lemma peel {r : ℝ} (μ : D.Law r) {V : Type} [Finite V] [Nonempty V]
    (u : V → ι → ℝ) {s : ℝ} (hrs : r + s ≤ 1)
    (small : ∀ i, D.C * ‖u i‖ ≤ s) :
    ∃ ρ : D.Law (r + s), ∀ {W : Type} {w : W → ι → ℝ} {δ : ℝ},
      D.Sample ρ w δ → D.Sample μ (fun i : V × W => u i.1 + w i.2) δ := by
  let := Fintype.ofFinite V
  apply D.peel_rare μ u hrs
  apply Finset.expect_le Finset.univ_nonempty
  intro i _
  apply le_trans _ (small i)
  refine mul_le_of_le_one_right (mul_nonneg D.C_pos.le (norm_nonneg _)) ?_
  rw [Real.exp_le_one_iff]
  linarith [(D.spent μ).1, small i]

end Width

end OAI.NumberTheory.Langlands.LatticeModifications
