module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.CriticalAPI

/-!
# Mixed expansions and critical losses needed in variation

We use **shifted** coordinates: diagonal input block at a single vertex
of width w is `1 + (w−1)/a`. Then expansion at a position with
one copy recovers the actual diagonal. Counts indexed by a Bool:
true = spread slot, false = truly individual.

Two-tier: after expansion of a PD target and attachment of arbitrary
spread slots of the faster tier with positive core matrix (such that
its elimination recovers the expansion in shifted units), we have a
bound on all critical shortening losses, uniform in the added layer
after taking the faster limit. We shorten only one packet at a time.
A packet has N or n leaves according as the target position was expanded
or not at the first stage.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm

variable {d : ℕ} {ι κ : Type}

def counts (p : ι → Bool) (n : ℕ) : ι → ℕ := fun i => if p i then n else 1

def Volume.mix (V : Volume d) (a : ℝ) (p : ι → Bool) (D : Sq d ι) :=
  limUnder atTop fun n => V.v (leaves a (counts p n) D)

open Classical in
def actual (a : ℝ) (D : Sq d ι) := base a ι + (D - 1)

open Classical in
/-- Expansion, shifted coordinates on input and output. -/
def buds (m : ι → ℕ) (D : Sq d ι) : Sq d (Copies m) :=
  1 + of fun i j =>
    (Real.sqrt (m i.1) * Real.sqrt (m j.1))⁻¹ • (D - 1) i.1 j.1

/-- For packet e and leaf j therein, rows to retain. -/
abbrev KeptBy {k : ℕ} (e : Fin k ↪ ι) (j : Fin k) :=
  {i : ι // ∀ j', i = e j' → j' ≤ j}

def shorten (a : ℝ) (D : Sq d ι) {k : ℕ} (e : Fin k ↪ ι) (j : Fin k)
    (r : Sq d Unit) : Sq d (KeptBy e j) :=
  bump a (D.submatrix Subtype.val Subtype.val)
    ⟨e j, fun _ h => (e.injective h.symm).le⟩ (-exitLength a r k j.val)

variable (A : StarSubalgebra ℝ (Mat d)) (a : ℝ) (V : Volume d)

structure Mixed : Prop where
  limit {ι : Type} [Fintype ι] (p : ι → Bool) {S : Type} {l : Filter S}
      {s : S → Sq d ι} {D : Sq d ι} {n : S → ℕ}
      (h : ∀ᶠ t in l, Herm A (s t)) (hs : Tendsto s l (𝓝 D)) (hn : Tendsto n l atTop) :
    Tendsto (fun t => V.v (leaves a (counts p (n t)) (s t))) l (𝓝 (V.mix a p D))
  lipschitz {ι : Type} [Fintype ι] (p : ι → Bool) :
    LocallyLipschitzOn {D : Sq d ι | Herm A D} (V.mix a p)
  remove {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {p : ι → Bool}
      {D : Sq d ι} (u : κ → ι) (v : τ → ι) (h : Herm A D)
      (huv : Function.Bijective (Sum.elim u v)) (hp : ∀ i, p (v i) = true)
      (hpos : Pos (D.submatrix v v)) :
    V.mix a p D = factor a (D.submatrix v v) * V.mix a (p ∘ u) (residual D u v)
  single {ι : Type} [Fintype ι] {D : Sq d ι} (h : Herm A D) :
    V.mix a (fun _ => false) D = V.v (actual a D)

  twoTier {κ : Type} [Fintype κ] (b : κ → Bool) {T : Sq d κ}
      (h : Herm A T) (hT : Pos T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in (atTop : Filter ℕ),
    ∀ {ι τ : Type} [Fintype ι] [Fintype τ] {p : ι → Bool} {D : Sq d ι}
      (u : Copies (counts b N) → ι) (v : τ → ι),
      Function.Bijective (Sum.elim u v) → (∀ i, p (u i) = (!(b i.1))) →
      (∀ i, p (v i) = true) →
      Herm A D → Pos (D.submatrix v v) →
      residual D u v = buds (counts b N) T →
      (|V.mix a p D / factor a (D.submatrix v v) - factor a T| ≤ ε) ∧
      ∀ᶠ n in (atTop : Filter ℕ),
      ∀ (i : κ) (k : ℕ) (e : Fin k ↪ Copies (counts p n)),
        (∀ x, x ∈ Set.range e ↔ ∃ j, x.1 = u ⟨i, j⟩) →
        ∀ j, k * V.v (shorten a (leaves a (counts p n) D) e j (pivot T i)) ≤
          ε * factor a (D.submatrix v v)

class MixedTheorem : Prop where
  result {d : ℕ} {A : StarSubalgebra ℝ (Mat d)} {a : ℝ} {V : Volume d} :
    Laws A a V → Mixed A a V

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
