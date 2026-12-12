module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Growth
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.RowMaps
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Basic
public import OAI.Analysis.BlockShear

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}
open CAT MeasureTheory Metric

/-- Submean in holomorphic gauges: boundary estimates are required
for internal sequences of boundary phases. -/
class HasHol (E : ThermalSystem w) : Prop where
  major {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, ContinuousOn (f i) (closedBall 0 1) ∧
      AnalyticOnNhd ℂ (f i) (ball 0 1))
    (g : (ι → ℂ) → (A ⇝ A))
    (hg : ∀ z, (∀ i, ‖z i‖ ≤ 1) → ∀ᶠ i in w.U, (g z).mat i = f i (z i))
    (x y : C(Circle, E A)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z w.U (𝓝 p) →
      dist (run (g (fun i => (z i : ℂ))) (x p)) (y p) ≤ c p) :
    dist (run (g 0) (wCenter x)) (wCenter y) ≤ ∫ z, c z ∂circleMeasure

/-- Families of square matrices for a specified register. -/
abbrev PostMat (A : ThermalReg w) := ∀ i, Matrix (A i) (A i) ℂ

/-- Matrix isomorphisms with tight operator and inverse norm bounds preserve cold states. -/
class TightFix (E : ThermalSystem w) : Prop where
  run_tight {A : ThermalReg w} (g : A ⇝ A) (hf : Bound w g.mat 0) (hb : Bound w g.back 0) :
    run g (E.cold A) = E.cold A

open Classical in
/-- Lower shear as a matrix isomorphism. Fallback in the nonmoderate case.
Moderate growth suffices: see `shear_mat`. -/
def shear (A : ThermalReg w) (f : PostMat A) : double w ◇ A ⇝ double w ◇ A :=
  if h : Moderate w f ∧ ∃ g : double w ◇ A ⇝ double w ◇ A,
      ∀ i, g.mat i = OAI.Analysis.BlockShear.lower (f i) then
    Classical.choose h.2
  else
    idG

variable {E : ThermalSystem w}

namespace RowMaps

variable (P : RowMaps E.cold)

/-- Leakage from x to y (in that order!). Pass raw matrix families;
most estimates will require moderate growth hypotheses. -/
def leak {A : ThermalReg w} (x y : E A) (f : PostMat A) : ℝ :=
  dist (P.paste x y) (run (shear A f) (P.paste x y))

structure Laws : Prop where
  nonneg {A} (x y : E A) (f : PostMat A) :
    0 ≤ P.leak x y f

  lip {A} (x y x' y' : E A) (f : PostMat A) :
    P.leak x y f ≤ P.leak x' y' f + 2 * max (dist x x') (dist y y')

  chord {A} (x y x' y' : E A) (f : PostMat A) (t : unitInterval) :
    P.leak (CAT.chord x x' t) (CAT.chord y y' t) f ≤
      (1 - (t:ℝ)) * P.leak x y f + (t:ℝ) * P.leak x' y' f

  congr {A} (x y : E A) {f g : PostMat A} (h : ∀ᶠ i in w.U, f i = g i) :
    P.leak x y f = P.leak x y g

  zero {A} (x y : E A) :
    P.leak x y (fun _ => 0) = 0

  neg {A} (x y : E A) (f : PostMat A) :
    P.leak x y (fun i => -f i) = P.leak x y f

  add {A} (x y : E A) {f g : PostMat A} (hf : Moderate w f) (hg : Moderate w g) :
    P.leak x y (fun i => f i + g i) ≤ P.leak x y f + P.leak x y g

  mul {A} (x y z : E A) {g f : PostMat A} (hg : Moderate w g) (hf : Moderate w f) :
    P.leak x z (fun i => g i * f i) ≤ 2 * (P.leak x y f + P.leak y z g)

  scale {A} (x y : E A) {f : PostMat A} (hf : Moderate w f) (r : ℝ) :
    P.leak x y (scale w r f) ≤ P.leak x y f + |r|

  equiv {A B} (s t : A ⇝ B) (x y : E A)
    {f : PostMat A} {g : PostMat B} (hf : Moderate w f) (hg : Moderate w g)
    (h : ∀ᶠ i in w.U, t.mat i * f i = g i * s.mat i) :
    P.leak (run s x) (run t y) g = P.leak x y f

  post {A} (t : A ⇝ A) (x y : E A)
    (ht : Moderate w t.mat) {f : PostMat A} (hf : Moderate w f) :
    P.leak x (run t y) (fun i => t.mat i * f i) = P.leak x y f

  pre {A} (s : A ⇝ A) (x y : E A)
    (hs : Moderate w s.mat) {f : PostMat A} (hf : Moderate w f) :
    P.leak x y (fun i => f i * s.mat i) = P.leak (run s x) y f

  par {A B} (x y : E A) (z : E B) {f : PostMat A} (hf : Moderate w f) :
    P.leak (x ⊠ z) (y ⊠ z) (fun i => f i ⊗ₖ (1 : Matrix (B i) (B i) ℂ)) =
      P.leak x y f

  par' {A B} (z : E B) (x y : E A) {f : PostMat A} (hf : Moderate w f) :
    P.leak (z ⊠ x) (z ⊠ y) (fun i => (1 : Matrix (B i) (B i) ℂ) ⊗ₖ f i) =
      P.leak x y f

  cold [TightFix E] (A : ThermalReg w) {f : PostMat A} (hf : Bound w f 0) :
    P.leak (E.cold A) (E.cold A) f = 0

  mode [TightFix E] {A} (M : ThermalReg w) (x : E A) {f : PostMat M}
    (hf : Bound w f 0) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ x)
      (fun i => f i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) = 0

  one [TightFix E] {A} (x : E A) :
    P.leak x x (fun _ => 1) = 0

  door [TightFix E] {A} (t : A ⇝ A) (x y : E A)
    (ht : Moderate w t.mat) :
    P.leak x y t.mat ≤ 2 * dist (run t x) y

  unitary [TightFix E] {M A : ThermalReg w}
    (x : E (M ◇ A)) (y : E A) (u : PostMat M)
    (hu : ∀ᶠ i in w.U, (u i)ᴴ * u i = 1) {f : PostMat (M ◇ A)} (hf : Moderate w f) :
    P.leak x (E.cold M ⊠ y)
      (fun i => (u i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) =
    P.leak x (E.cold M ⊠ y) f

  fee {fee : ∀ {A}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) {A} (x y : E A) {t : ℝ} (ht : 0 ≤ t) :
    P.leak x y (Leakage.scale w (-t) (fun _ => 1)) ≤ 2 * fee x y t

  slide {fee : ∀ {A}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) {A} (x y x' y' : E A) {t : ℝ} (ht : 0 ≤ t)
    {d : ℝ} (hx : fee x x' t ≤ d) (hy : fee y' y t ≤ d)
    {f : PostMat A} (hf : Moderate w f) :
    P.leak x y (Leakage.scale w (-(2*t)) f) ≤ 4 * P.leak x' y' f + 12 * d

  /-- Submean. Test the majorant at limiting boundary phases;
  the matrices at boundary phases may use internal arguments. -/
  major [HasHol E] {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (x y : C(Circle, E A)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z w.U (𝓝 p) →
      P.leak (x p) (y p) (fun i => f i (z i)) ≤ c p) :
    P.leak (wCenter x) (wCenter y) (fun i => f i 0) ≤ ∫ z, c z ∂circleMeasure

  /-- Maximum principle at any tuple of interior (or boundary) points. -/
  maximum [HasHol E] {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (x y : E A) {C : ℝ}
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) →
      P.leak x y (fun i => f i (z i)) ≤ C)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    P.leak x y (fun i => f i (z i)) ≤ C

  /-- Diagonal contraction on modes except for a fraction ρ of the rows,
  with gain at most exp(S/temp) there. -/
  diag [TightFix E] [HasHol E] {M A : ThermalReg w}
    (x : E (M ◇ A)) (y : E A)
    {f : PostMat (M ◇ A)} (hf : Moderate w f)
    (S : ℝ) (bad : ∀ i, Finset (M i)) (ρ : ℝ)
    (hs : 0 ≤ S) (hp : Tendsto (fun i => ((bad i).card : ℝ) / M.dim i) w.U (𝓝 ρ))
    (d : ∀ i, M i → ℂ)
    (hd : ∀ᶠ i in w.U, ∀ j, ‖d i j‖ ≤ Real.exp ((if j ∈ bad i then S else 0) / w.temp i)) :
    P.leak x (E.cold M ⊠ y)
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x (E.cold M ⊠ y) f + 4 * S * Real.sqrt ρ

end RowMaps

class ShearLaws : Prop where
  law {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} (P : RowMaps E.cold) : P.Laws
  shearMat {ι : Type} {w : ThermalScale ι} (A : ThermalReg w) {f : PostMat A} (hf : Moderate w f)
    (i : ι) : (shear A f).mat i = OAI.Analysis.BlockShear.lower (f i)

theorem RowMaps.law [ShearLaws] (P : RowMaps E.cold) : P.Laws := ShearLaws.law P

theorem shear_mat [ShearLaws] (A : ThermalReg w) {f : PostMat A} (hf : Moderate w f)
    (i : ι) : (shear A f).mat i = OAI.Analysis.BlockShear.lower (f i) := ShearLaws.shearMat A hf i

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
