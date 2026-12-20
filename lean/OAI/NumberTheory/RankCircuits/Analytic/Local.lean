module

public import OAI.NumberTheory.RankCircuits.Sharp.Batch

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Real DeskTheory Sharp

/-- Radial mass of the overlap of r times a band with another. -/
def Band.overlapMu (A B : Band) (r : ℝ) : ℝ :=
  max 0 ((max (r*A.a) B.a)⁻¹ - (min (r*A.b) B.b)⁻¹)

namespace Analytic

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {S : Scene}

namespace Local

/-- Residue modulo q, in coordinates. -/
def mod (q : ℕ) (x : 𝓞 K) (i : Free.ChooseBasisIndex ℤ (𝓞 K)) : ZMod q :=
  (RingOfIntegers.basis K).repr x i

/-- Cost of adding a request is bounded by b. -/
def AddBound {α : Type} {P : Setup F S} (x : Desk P α)
    (v : FinPlace F) (k : ℕ) (s : ℝ) (f : α → 𝓞 K) (b : ℝ) : Prop :=
  ∀ t, x.ctx.Q (some v) 0 (t + Flow.Test.exact s (mod (v.1.val ^ k) ∘ f)) ≤
    x.ctx.Q (some v) 0 t + b

end Local

/-- Local cost bounds at an unramified prime. -/
structure RebatesAt (P : Setup F S) (K : Type) [Field K] [NumberField K]
    (p : Nat.Primes) (v : FinEmb F p) : Prop where
  /-- Single tag, small depth. -/
  tag {α : Type} (x : Desk P α) (A : Band) (hA : A.b ≤ 2*A.a)
      (m : ℕ) (ι : K →+* F) (f : α → 𝓞 K) (tag : PowerTag ι A m x f)
      (s : ℝ) (h : 0 < s) (hs : s * A.b < log p.val) :
    Local.AddBound x ⟨p,v⟩ m s f
      (s * (finrank ℚ K * m * log p.val - m * A.ell))
  /-- Multiple collisions, large depth relative to high band. -/
  multi {I α : Type} [Fintype I] (x : Desk P α)
      (A : I → Band) (B : Band)
      (hA : ∀ i, (A i).b ≤ 2*(A i).a)
      (hB : B.b ≤ 2*B.a)
      (sep : Pairwise (fun i j ↦ (A i).b < (A j).a ∨ (A j).b < (A i).a))
      (lt : ∀ i, (A i).b < B.a)
      (m : I → ℕ) (n : ℕ)
      (ι : I → K →+* F) (κ : K →+* F)
      (f g : α → 𝓞 K)
      (hf : ∀ i, PowerTag (ι i) (A i) (m i) x f)
      (hg : PowerTag κ B n x g)
      (k : ℕ) (hk : k = n + ∑ i, m i)
      (s : ℝ) (h : 0 < s) (hs : k * log p.val < s * B.a)
      (J : I → Finset ℕ) (pos : ∀ i, ∀ j ∈ J i, 0 < j)
      (hit : ∀ i, ∀ j ∈ J i, ∀ a : 𝓞 K,
        ‖v (κ a) - v (ι i a) ^ (p.val ^ j)‖ < 1) :
    Local.AddBound x ⟨p,v⟩ k s (f-g)
      (s * (finrank ℚ K * k * log p.val) -
        n * log p.val * ∑ i, (m i : ℝ) * ∑ j ∈ J i, (A i).overlapMu B ((p.val : ℝ)^j))

class Rebates (P : Setup F S) : Prop where
  rebate (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) (hp : ¬ (p.val : ℤ) ∣ discr K)
    (v : FinEmb F p) : RebatesAt P K p v

end Analytic

end OAI.NumberTheory.RankCircuits
