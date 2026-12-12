module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# IsRelativeFiltration monodromy and the admissibility condition on a punctured disk

For each finite power cover with unipotent monodromy we require a
weight-preserving holomorphic extension of the Hodge filtration, and a
relative monodromy filtration. The monodromy convention uses the inverse
of the continuation matrix for the shift in logarithmic coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Filter
open scoped Topology Matrix.Norms.Elementwise

namespace Monodromy

/-- Integer-indexed filtration data (direction and boundedness imposed
when used). -/
abbrev Fil (n : Type) := ℤ → Submodule ℂ (n → ℂ)

/-- In `W j ∩ M a`, the subspace by which one quotients for
`gr^M_a gr^W_j`. -/
def iteratedGradedDenominator {n : Type} (W M : Fil n) (j a : ℤ) : Submodule ℂ (n → ℂ) :=
  (W (j-1) ⊓ M a) ⊔ (W j ⊓ M (a-1))

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Given finite increasing filtrations `W M`, the half-condition toward
the relative monodromy filtration: `N` respects W, lowers M by two, and
has Lefschetz **injections**. -/
structure IsWeakRelativeFiltration (N : Matrix n n ℂ) (W M : Fil n) : Prop where
  map_W (j : ℤ) : (W j).map N.mulVecLin ≤ W j
  map_M (a : ℤ) : (M a).map N.mulVecLin ≤ M (a-2)
  inj (j : ℤ) (i : ℕ) (x : n → ℂ) :
    x ∈ W j ⊓ M (j+i) → N^i *ᵥ x ∈ iteratedGradedDenominator W M j (j-i) → x ∈ iteratedGradedDenominator W M j (j+i)

/-- Given finite increasing filtrations `W M`, the condition that `M` be the
relative monodromy filtration. -/
structure IsRelativeFiltration (N : Matrix n n ℂ) (W M : Fil n) : Prop
    extends IsWeakRelativeFiltration N W M where
  surj (j : ℤ) (i : ℕ) (y : n → ℂ) :
    y ∈ W j ⊓ M (j-i) →
    ∃ x ∈ W j ⊓ M (j+i), N^i *ᵥ x - y ∈ iteratedGradedDenominator W M j (j-i)

/-- Monodromy parameter on power cover. -/
def qCover (d : ℕ) (z : ℂ) : ℂ :=
  Function.Periodic.qParam d z

/-- Degree of a power cover with unipotent monodromy. -/
def IsUnipotentCover (T : Matrix n n ℂ) (d : ℕ) : Prop :=
  0 < d ∧ IsNilpotent (T ^ d - 1)

/-- IsQuasiUnipotent-unipotent. -/
def IsQuasiUnipotent (T : Matrix n n ℂ) : Prop :=
  ∃ d, IsUnipotentCover T d

/-- Nilpotent log formula (for unipotent input). -/
def unipotentLog (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i ∈ Finset.range (Fintype.card n), ((-1 : ℚ) ^ (i+1) / i) • (A - 1) ^ i

open Classical in
/-- Logarithm of unipotent part, for quasi-unipotent monodromy. -/
def logarithm (T : Matrix n n ℂ) : Matrix n n ℂ :=
  if h : IsQuasiUnipotent T then (h.choose : ℚ)⁻¹ • unipotentLog (T ^ h.choose) else 0

/-- Holomorphic extension condition on a power cover with log `d N`,
including strictness for W, via gauge. -/
def HasLimitHodgeFiltration (N : Matrix n n ℂ) (W : Fil n) (F : ℂ → Fil n) (d : ℕ) (G : Fil n) : Prop :=
  ∃ g : ℂ → Matrix n n ℂ,
    AnalyticAt ℂ g 0 ∧ g 0 = 1 ∧
    (∀ᶠ q in 𝓝 0, ∀ j, (W j).map (g q).mulVecLin ≤ W j) ∧
    ∀ᶠ z in comap Complex.im atTop, ∀ p,
      F z p = (G p).map (NormedSpace.exp (z • N) * g (qCover d z)).mulVecLin

end Monodromy

open Monodromy

/-- Sufficient boundary condition on a punctured disk. The inputs (not
tested) are the data from a graded-polarizable variation: inverse
monodromy matrix `T`, weight filtration `W`, Hodge filtration `F`. -/
structure AdmissibleBoundary {n : Type} [DecidableEq n] [Fintype n]
    (T : Matrix n n ℂ) (W : Fil n) (F : ℂ → Fil n) : Prop where
  quasi : IsQuasiUnipotent T
  nil : IsNilpotent (logarithm T)
  exp (d : ℕ) : IsUnipotentCover T d → NormedSpace.exp ((d : ℂ) • logarithm T) = T ^ d
  boundary : ∃ H : MHS n,
    IsRelativeFiltration (logarithm T) W H.W ∧ ∀ d, IsUnipotentCover T d → HasLimitHodgeFiltration (logarithm T) W F d H.F

/-- An inheritance criterion, at a specified covering degree. An
ingredient toward admissibility of generators.

We embed the family `(W,F)` of mixed Hodge structures rationally, respecting
weights and intertwining log matrices `N,N'`, into data specified by a
holomorphic gauge `g'` from a fixed limit Hodge filtration `H'.F`. Not
assuming strictness or any pure structures for this target: just that it
has a mixed Hodge structure `H'` at the corner and the **weak** relative
property. Then we get a limit mixed Hodge structure for the source, the
extension condition, and the full relative property. -/
def Monodromy.InjectionCriterion : Prop :=
  ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (N : Matrix n n ℂ) (W : Fil n) (F : ℂ → Fil n)
    (N' : Matrix m m ℂ) (W' : Fil m) (H' : MHS m) (g' : ℂ → Matrix m m ℂ)
    (J : Matrix m n ℂ) (d : ℕ),
    0 < d →
    (∀ j, (W j).map N.mulVecLin ≤ W j) →
    (∀ᶠ z in comap Complex.im atTop, ∃ H : MHS n, H.W = W ∧ H.F = F z) →
    Monotone W' → (∃ j, W' j = ⊥) → (∃ j, W' j = ⊤) →
    IsWeakRelativeFiltration N' W' H'.W → AnalyticAt ℂ g' 0 → g' 0 = 1 →
    Function.Injective J.mulVec →
    IsRationalPoint ℚ J → J * N = N' * J →
    (∀ j, (W j).map J.mulVecLin ≤ W' j) →
    (∀ᶠ z in comap Complex.im atTop, ∀ p,
      (F z p).map J.mulVecLin ≤
        (H'.F p).map (NormedSpace.exp (z • N') * g' (qCover d z)).mulVecLin) →
    ∃ H : MHS n, IsRelativeFiltration N W H.W ∧ HasLimitHodgeFiltration N W F d H.F

/-! ## Power maps in the relative property -/

namespace Monodromy

variable {n : Type} [DecidableEq n] [Fintype n]
variable {N : Matrix n n ℂ} {W M : Fil n}

namespace IsWeakRelativeFiltration

lemma pow_W (h : IsWeakRelativeFiltration N W M)
    {j : ℤ} (i : ℕ) {x} (hx : x ∈ W j) : N^i *ᵥ x ∈ W j := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact h.map_W _ ⟨_, ih, rfl⟩

lemma pow_M (h : IsWeakRelativeFiltration N W M)
    {a : ℤ} (i : ℕ) {x} (hx : x ∈ M a) : N^i *ᵥ x ∈ M (a-2*i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ', ← mulVec_mulVec, show a-2*(i.succ : ℤ) = a-2*i-2 by omega]
    exact h.map_M _ ⟨_, ih, rfl⟩

lemma pow_inf (h : IsWeakRelativeFiltration N W M)
    (j : ℤ) (i : ℕ) {x} (hx : x ∈ W j ⊓ M (j+i)) : N^i *ᵥ x ∈ W j ⊓ M (j-i) :=
  ⟨h.pow_W i hx.1, by rw [show j-i = j+i-2*i by omega]; exact h.pow_M i hx.2⟩

lemma pow_lower (h : IsWeakRelativeFiltration N W M)
    (j : ℤ) (i : ℕ) {x} (hx : x ∈ iteratedGradedDenominator W M j (j+i)) :
    N^i *ᵥ x ∈ iteratedGradedDenominator W M j (j-i) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mulVec_add]
  apply Submodule.add_mem_sup
  · exact ⟨h.pow_W i hu.1, by rw [show j-i = j+i-2*i by omega]; exact h.pow_M i hu.2⟩
  · exact ⟨h.pow_W i hv.1, by rw [show j-i-1 = j+i-1-2*i by omega]; exact h.pow_M i hv.2⟩

lemma smul (h : IsWeakRelativeFiltration N W M) {c : ℂ} (hc : c ≠ 0) :
    IsWeakRelativeFiltration (c • N) W M where
  map_W j := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mulVecLin_apply, smul_mulVec]
    exact (W j).smul_mem _ (h.map_W _ ⟨_,hx,rfl⟩)
  map_M a := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mulVecLin_apply, smul_mulVec]
    exact (M (a-2)).smul_mem _ (h.map_M _ ⟨_,hx,rfl⟩)
  inj j i x hx hlow := by
    rw [smul_pow, smul_mulVec, Submodule.smul_mem_iff _ (pow_ne_zero _ hc)] at hlow
    exact h.inj j i x hx hlow

end IsWeakRelativeFiltration

lemma IsRelativeFiltration.smul (h : IsRelativeFiltration N W M) {c : ℂ} (hc : c ≠ 0) : IsRelativeFiltration (c • N) W M where
  toIsWeakRelativeFiltration := h.toIsWeakRelativeFiltration.smul hc
  surj j i y hy := by
    obtain ⟨x,hx,hxy⟩ := h.surj j i y hy
    refine ⟨(c^i)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rwa [smul_pow, smul_mulVec, mulVec_smul, smul_inv_smul₀ (pow_ne_zero _ hc)]

end Monodromy

end OAI.NumberTheory.Transcendence.IteratedPeriods
