module

public import OAI.NumberTheory.Langlands.Noise.Setup
public import OAI.NumberTheory.Langlands.Noise.Register
public import OAI.NumberTheory.Langlands.Noise.Gates
public import OAI.Probability.Langlands.Cov.Shear
public import OAI.SetTheory.Langlands.Few

/-!
# Interface: thermal profiles

See P8 and P9 sw:C3:scalar; also incorporates a low-list
simulation capability like P8.

Given coefficient fields `S : Setup E K`, length `k` and denominator `D`,
use `P := palette S k D`. The data are available for each length separately;
estimates are eventually valid (uniform e.g. in the physical geometry).
The target is `Thermal`.

In raw state units of a physical register `G`, temperature changes of 1 on
a scalar word have size `speed G K k`. The profiles are supplied at a single
baseline temperature; translate by `warm` to get lines. On the scalar chart,
increasing log standard deviation approximates cooling (negative `warm`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open ArithmeticGeometry.Langlands

open EN Probability.Langlands.Cov Lab Filter
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Covariance within profile estimates. -/
structure Fits (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Point ι) : Prop where
  norm_le : ‖Q.val‖ ≤ bound k
  inv_le : ‖Q.val⁻¹‖ ≤ bound k

/-- Unit of distance on profiles. -/
def speed (G : Geo finiteKit) (K : Type)
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] (k : ℕ) : ℝ :=
  √(rate G (.ofFinite (Word K k)))

/-- Profiles and word operations. -/
structure Palette (S : Setup E K) (k D : ℕ) where
  profile (G : Geo finiteKit) {ι : Type} [Fintype ι] :
    (ι → ℕ) → Point ι → State G (stack ι (Word K k))
  /-- Simulation of scalar multiplication; linear up to small lists. -/
  lin : ℂ → Word K k → Word K k
  /-- Smaller-list correction to multiplication (when denominator grows). -/
  corr : ℕ → ℕ → E → Word K k → Word K k

namespace Palette

open SetTheory.Langlands

variable {S : Setup E K} {k D : ℕ} (P : Palette S k D)
local notation "A" => Word K k

instance : Nonempty (Palette S k D) :=
  ⟨⟨fun _ _ _ ↦ 0, 0, 0⟩⟩

/-- One-coordinate profile at log standard deviation `t`. -/
def scalar (G : Geo finiteKit) (j : ℕ) (t : ℝ) : State G (.ofFinite A) :=
  push singleGate (P.profile G (fun _ ↦ j) (diag (fun _ ↦ t)))

/-- An allowed entry of a shear, from level `i` to level `j`, with given
nominal complex value and concrete word map. -/
inductive Arrow (i j : ℕ) : ℂ → (A → A) → Prop where
  | lin {z} (hz : ‖z‖ ≤ bound k) : Arrow i j z (P.lin z)
  | mul {c} (hij : i < j) (hc : Coeff S k D c) :
      Arrow i j (S.σ c) (fun x ↦ Word.red k (S.τ c) * x)
  | corr {c a} (hij : i < j) (ha : 0 < a) (hc : Coeff S k (a * D) c) :
      Arrow i j (S.σ c) (P.corr i j c)
  | neg {z f} : Arrow i j z f → Arrow i j (-z) (-f)

/-- Allowed block. -/
def Arrows {ι κ : Type} [Fintype ι] (l : ι → ℕ) (m : κ → ℕ)
    (M : Matrix κ ι ℂ) (g : (ι → A) → κ → A) : Prop :=
  ∃ f : κ → ι → A → A,
    (∀ j i, P.Arrow (l i) (m j) (M j i) (f j i)) ∧
    ∀ x j, g x j = ∑ i, f j i (x i)

/-- Exact product and naturality identities, valid at any length. -/
structure Exact : Prop where
  prod {G} (hG : Physical G) {ι κ} [Fintype ι] [Fintype κ]
      (l : ι → ℕ) (m : κ → ℕ) (Q : Point ι) (R : Point κ) :
    push sumGate (P.profile G (Sum.elim l m) (Q.prod R)) =
      P.profile G l Q ⊗ₑ P.profile G m R
  reindex {G} (hG : Physical G) {ι κ} [Fintype ι] [Fintype κ]
      (l : ι → ℕ) (e : ι ≃ κ) (Q : Point ι) :
    push (reindexGate e) (P.profile G l Q) =
      P.profile G (l ∘ e.symm) (Q.reindex e)
  even {G} (hG : Physical G) {ι} [Fintype ι] (l : ι → ℕ) (Q : Point ι) :
    IsEven (.ofFinite (ι → A)) (P.profile G l Q)
  caps {G} (hG : Physical G) {ι} [Fintype ι] (l : ι → ℕ) (Q : Point ι) :
    Caps (.ofFinite (ι → A)) (P.profile G l Q) 0 (mass K k)
  dist_zero {G} (hG : Physical G) {ι} [Fintype ι] (l : ι → ℕ) (Q : Point ι) :
    dist (P.profile G l Q) 0 ≤ speed G K k * (mass K k * √(Fintype.card ι))
  height {V : Type} (W : World finiteKit V) [GoodWorld W] (hG : Physical W.gen)
      {ι} [Fintype ι] (l : ι → ℕ) (Q : Point ι) :
    W.height (P.profile W.gen l Q) = 0
  continuous {G} (hG : Physical G) {ι} [Fintype ι] (l : ι → ℕ) :
    Continuous (P.profile G l)
  mem {G} (hG : Physical G) {Z} (hz : Stable (G := G) Z)
      {ι} [Fintype ι] (l : ι → ℕ) (Q : Point ι) :
    P.profile G l Q ∈ Z _
  lin_zero (x) : P.lin 0 x = 0
  lin_apply_zero (z) : P.lin z 0 = 0
  corr_apply_zero (i j c) : P.corr i j c 0 = 0

/-- Small lists. -/
structure Clean : Prop where
  lin_add {z w} (hz : ‖z‖ ≤ bound k) (hw : ‖w‖ ≤ bound k) :
    Few (listSize k) (fun x ↦ P.lin (z + w) x - P.lin z x - P.lin w x)
  lin_mul {z w} (hz : ‖z‖ ≤ bound k) (hw : ‖w‖ ≤ bound k) :
    Few (listSize k) (fun x ↦ P.lin (z * w) x - P.lin z (P.lin w x))
  lin_fewAdd {z} (hz : ‖z‖ ≤ bound k) :
    FewAdd (listSize k) (P.lin z)
  lin_coeff {c d} (hd : Den k d) (hc : Coeff S k d c) :
    Few (listSize k) (fun x ↦ P.lin (S.σ c) x - Word.red k (S.τ c) * x)
  corr_coeff {i j a c} (hij : i < j) (hj : Level k j)
      (ha : 0 < a) (hc : Coeff S k (a * D) c) :
    Few (a ^ Module.finrank ℚ E)
      (fun x ↦ P.corr i j c x - Word.red k (S.τ c) * x)

/-- Metric and shear estimates, uniformly up to the indicated sizes
of index types. In the covariance transport estimates the actual
word gate acts positively (pushforward, not "reading action"). -/
structure Good (n : ℕ) : Prop extends P.Exact, P.Clean where
  dist_est {G} (hG : Physical G) {ι} [Fintype ι] [DecidableEq ι]
      (hι : Fintype.card ι ≤ n) {l : ι → ℕ} (hl : ∀ i, Level k (l i))
      {Q R} (hQ : Fits k Q) (hR : Fits k R) :
    |dist (P.profile G l Q) (P.profile G l R) - speed G K k * dist Q R| ≤
      speed G K k * (loss k * dist Q R + tiny k)
  scalar_warm {G} (hG : Physical G) {j} (hj : Level k j) {t s : ℝ}
      (ht : |t| ≤ (k : ℝ) ^ (0.87 : ℝ)) (hs : |s| ≤ (k : ℝ) ^ (0.87 : ℝ)) :
    dist (warm (P.scalar G j t) (t - s)) (P.scalar G j s) ≤
      speed G K k * (loss k * |t - s|)
  profile_warm {G} (hG : Physical G) {ι} [Fintype ι] [DecidableEq ι]
      (hι : Fintype.card ι ≤ n) {l : ι → ℕ} (hl : ∀ i, Level k (l i))
      {Q R : Point ι} (hQ : Fits k Q) {t : ℝ}
      (ht : |t| ≤ (k : ℝ) ^ (0.87 : ℝ)) (h : R.val = Real.exp (2 * t) • Q.val) :
    dist (warm (P.profile G l Q) (-t)) (P.profile G l R) ≤
      speed G K k * (loss k * |t|)
  lower_est {G} (hG : Physical G) {ι κ} [Fintype ι] [Fintype κ]
      [DecidableEq ι] [DecidableEq κ]
      (hι : Fintype.card ι ≤ n) (hκ : Fintype.card κ ≤ n)
      {l : ι ⊕ κ → ℕ} (hl : ∀ i, Level k (l i)) {Q} (hQ : Fits k Q)
      {M g} (hg : P.Arrows (l ∘ Sum.inl) (l ∘ Sum.inr) M g) :
    dist (push (lowerGate g) (P.profile G l Q)) (P.profile G l (lower M • Q)) ≤
      speed G K k * tiny k
  upper_est {G} (hG : Physical G) {ι κ} [Fintype ι] [Fintype κ]
      [DecidableEq ι] [DecidableEq κ]
      (hι : Fintype.card ι ≤ n) (hκ : Fintype.card κ ≤ n)
      {l : ι ⊕ κ → ℕ} (hl : ∀ i, Level k (l i)) {Q} (hQ : Fits k Q)
      {M g} (hg : P.Arrows (l ∘ Sum.inr) (l ∘ Sum.inl) M g) :
    dist (push (upperGate g) (P.profile G l Q)) (P.profile G l (upper M • Q)) ≤
      speed G K k * tiny k

end Palette

/-- Global specifications for a single field setup. -/
structure Spec (S : Setup E K) (P : ∀ k D, Palette S k D) : Prop where
  laws (k D) : (P k D).Exact
  eventually_good (n) : ∀ᶠ k in atTop, ∀ D, Den k D → (P k D).Good n

/-- The thermal palette. -/
def palette (S : Setup E K) : ∀ k D, Palette S k D :=
  Classical.epsilon (Spec S)

/-- Target thermal package. -/
class Thermal : Prop where
  spec {E K : Type} [Field E] [NumberField E]
      [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      (S : Setup E K) : Spec S (palette S)

theorem exact_palette [Thermal] (S : Setup E K) (k D) : (palette S k D).Exact :=
  (Thermal.spec S).laws ..

theorem eventually_good [Thermal] (S : Setup E K) (n) :
    ∀ᶠ k in atTop, ∀ D, Den k D → (palette S k D).Good n :=
  (Thermal.spec S).eventually_good n

end OAI.NumberTheory.Langlands.Noise
