module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonAtlas
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ConjugateRealizationTheory
public import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricSystemFacts
public import OAI.Analysis.Nash.Theory
public import OAI.Analysis.Nash.Matrix
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField
public import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict
import OAI.NumberTheory.Transcendence.Groups.BotTwist

/-!
# Algebra of geometric comparison germs

Geometric comparison germs are compatible with the tensor operations on
realization systems. The analytic compatibility conditions describe how
germs pull back, change frames and propagate under conjugation.
-/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry Filter Groups Matrix MumfordTate OAI.Analysis.Nash Topology
open scoped Kronecker Matrix.Norms.Elementwise

private lemma analyticAt_kronecker {m n p q : Type} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] {ι : Type} [Fintype ι] {x : ι → ℂ}
    {A : (ι → ℂ) → Matrix m n ℂ} {B : (ι → ℂ) → Matrix p q ℂ}
    (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x) :
    AnalyticAt ℂ (fun y => A y ⊗ₖ B y) x :=
  MatrixAnalytic.analyticAt_matrix_iff.mpr fun i j =>
    (MatrixAnalytic.AnalyticAt.matrix_apply hA i.1 j.1).fun_mul
      (MatrixAnalytic.AnalyticAt.matrix_apply hB i.2 j.2)


section

variable {K L : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Total matrix version of `TensorExpr.eval` on GL.
Pattern adapted from `Groups.RSys.Matrix`. -/
@[expose] noncomputable def matEval (e : TensorExpr) (A : Matrix n n ℂ) :
    Matrix (e.idx n) (e.idx n) ℂ :=
  TensorExpr.rec (motive := fun e => Matrix (e.idx n) (e.idx n) ℂ)
    A 1 (fun _ _ B C => fromBlocks B 0 0 C) (fun _ _ B C => B ⊗ₖ C) (fun _ B => (B⁻¹)ᵀ) e

variable (e f : TensorExpr) (A : Matrix n n ℂ)

lemma matEval_x : matEval .x A = A := rfl
lemma matEval_one : matEval .one A = 1 := rfl
lemma matEval_plus : matEval (e.plus f) A = fromBlocks (matEval e A) 0 0 (matEval f A) := rfl
lemma matEval_tens : matEval (e.tens f) A = matEval e A ⊗ₖ matEval f A := rfl
lemma matEval_dual : matEval e.dual A = ((matEval e A)⁻¹)ᵀ := rfl

lemma matEval_val (g : GL n ℂ) : matEval e g.val = (e.eval g).val := by
  induction e with
  | x => rfl
  | one => rfl
  | plus _ _ ih jh => rw [matEval_plus, TensorExpr.eval_plus, ih, jh]; rfl
  | tens _ _ ih jh => rw [matEval_tens, TensorExpr.eval_tens, ih, jh]; rfl
  | dual _ ih => rw [matEval_dual, TensorExpr.eval_dual, ih, glDual_val, coe_units_inv]

namespace ComparisonGerm

open MatrixAnalytic

variable {ι : Type} [Fintype ι] {x : ι → ℂ}
variable {X : RSys (aclQ x) HT n} {Y : RSys (aclQ x) HT m}
variable {c : (ι → ℂ) → Matrix n n ℂ} {d : (ι → ℂ) → Matrix m m ℂ}

lemma isUnit (h : ComparisonGerm x X c) : IsUnit (c x) := h.value.symm ▸ X.P.isUnit

lemma det_ne_zero (h : ComparisonGerm x X c) : (c x).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero

lemma eventually_isUnit (h : ComparisonGerm x X c) : ∀ᶠ y in 𝓝 x, IsUnit (c y) :=
  (h.analytic.matrix_det.continuousAt.eventually_ne h.det_ne_zero).mono fun _ hy =>
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)

theorem unit (x : ι → ℂ) : ComparisonGerm x (.unit ..) (fun _ => 1) where
  geo := .unit
  analytic := analyticAt_const
  value := rfl
  travels := Eventually.of_forall fun σ => ⟨_,.unit (conjugateField_parameterField σ x),rfl⟩

theorem sum (h : ComparisonGerm x X c) (h' : ComparisonGerm x Y d) :
    ComparisonGerm x (X.sum Y) (fun y => fromBlocks (c y) 0 0 (d y)) where
  geo := h.geo.sum h'.geo
  analytic := h.analytic.fromBlocks analyticAt_const analyticAt_const h'.analytic
  value := by rw [h.value,h'.value]; rfl
  travels := by
    filter_upwards [h.travels,h'.travels]
    rintro _ ⟨_,ht,he⟩ ⟨_,ht',he'⟩
    exact ⟨_,ht.sum ht', by rw [he,he']; rfl⟩

theorem tens (h : ComparisonGerm x X c) (h' : ComparisonGerm x Y d) :
    ComparisonGerm x (X.tens Y) (fun y => c y ⊗ₖ d y) where
  geo := h.geo.tens h'.geo
  analytic := analyticAt_kronecker h.analytic h'.analytic
  value := by rw [h.value,h'.value]; rfl
  travels := by
    filter_upwards [h.travels,h'.travels]
    rintro _ ⟨_,ht,he⟩ ⟨_,ht',he'⟩
    exact ⟨_,ht.tens ht', by rw [he,he']; rfl⟩

theorem dual (h : ComparisonGerm x X c) : ComparisonGerm x X.dual (fun y => ((c y)⁻¹)ᵀ) where
  geo := h.geo.dual
  analytic := (h.analytic.matrix_inv h.isUnit).matrix_transpose
  value := by rw [h.value,RSys.dual_P,glDual_val,coe_units_inv]
  travels := by
    filter_upwards [h.travels]
    rintro _ ⟨_,ht,he⟩
    exact ⟨_,ht.dual, by rw [he,RSys.dual_P,glDual_val,coe_units_inv]⟩

theorem eval (h : ComparisonGerm x X c) (e : TensorExpr) :
    ComparisonGerm x (X.eval e) (fun y => matEval e (c y)) := by
  induction e with
  | x => exact h
  | one => exact unit x
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual

theorem reindex (h : ComparisonGerm x X c) (e : n ≃ m) :
    ComparisonGerm x (X.reindex e) (fun y => (c y).submatrix e.symm e.symm) where
  geo := h.geo.reindex e
  analytic := h.analytic.matrix_submatrix _ _
  value := by rw [h.value]; rfl
  travels := by
    filter_upwards [h.travels]
    rintro _ ⟨_,ht,he⟩
    exact ⟨_,ht.reindex e, by rw [he]; rfl⟩

theorem bot (x : ι → ℂ) {X : RSys ⊥ HT n} (hx : GeometricSystem ⊥ X) :
    ComparisonGerm x (X.restrict (aclQ x) id) (fun _ => X.P.val) where
  geo := hx.base bot_le
  analytic := analyticAt_const
  value := rfl
  travels := Eventually.of_forall fun σ =>
    ⟨_,(hx.isConjugateRealization_self (Fixes.bot σ)).base bot_le (conjugateField_parameterField σ x),rfl⟩

theorem tateTwist [GeometricSystemFacts] (h : ComparisonGerm x X c) (a : ℤ) :
    ComparisonGerm x (X.tateTwist (archTate _) a) (fun y => tatePeriod ^ a • c y) where
  geo := h.geo.tateTwist a
  analytic := analyticAt_const.fun_smul h.analytic
  value := by rw [h.value,RSys.tateTwist_P,gl1_archTate_P,gl_smul_val,Units.val_zpow_eq_zpow_val]; rfl
  travels := by
    filter_upwards [h.travels]
    rintro _ ⟨_,ht,he⟩
    refine ⟨_,ht.tateTwist a, ?_⟩
    rw [he,RSys.tateTwist_P,gl1_archTate_P,gl_smul_val,Units.val_zpow_eq_zpow_val]; rfl

/-- For cells, the interpolation condition just says that the germ
interpolates the actual comparisons, with the given de Rham frame and
some Betti frame. -/
theorem cell_iff [ConjugateRealizationTheory] {k : Type} [Field k] {s : k →+* ℂ}
    {Z : Cell (SchFT k)} {i : ℤ} (r : Z.Frames s i n) (hs : LandsIn s (aclQ x)) :
    ComparisonGerm x (r.arch _) c ↔
      AnalyticAt ℂ c x ∧ c x = r.period.val ∧
      ∀ᶠ σ : GalC in galNear (aclQ x), ∃ q : Z.Frames (σ.toRingHom.comp s) i n,
        r.d = q.d ∧ c (σ ∘ x) = q.period.val := by
  constructor
  · intro h
    refine ⟨h.analytic, h.value, ?_⟩
    filter_upwards [h.travels]
    rintro σ ⟨_,ht,he⟩
    obtain ⟨q,hd,rfl⟩ := ht.cell_lift hs
    exact ⟨q,hd,he⟩
  · rintro ⟨ha,hx,h⟩
    refine ⟨.cell r hs,ha,hx,?_⟩
    filter_upwards [h]
    rintro σ ⟨q,hd,he⟩
    exact ⟨_,.cell (conjugateField_parameterField σ x) r q hs rfl hd,he⟩

end ComparisonGerm

end

/-! ## Interpolation theory -/

/-- Persistence and propagation of interpolants. -/
class ComparisonGermTheory : Prop extends ConjugateRealizationTheory, AbsoluteTransport, NashTheory where
  congr {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {X : RSys (aclQ x) HT n} {c d} (h : ComparisonGerm x X c) (he : c =ᶠ[𝓝 x] d) :
    ComparisonGerm x X d
  pull {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {κ : Type} [Fintype κ] {y : κ → ℂ}
    {X : RSys (aclQ x) HT n} {c} (h : ComparisonGerm x X c) {f : (κ → ℂ) → ι → ℂ}
    (hf : NashAt y f) (he : f y = x) :
    ComparisonGerm y (X.restrict (aclQ y) id) (c ∘ f)
  changeFrames {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {X : RSys (aclQ x) HT n} {c} (h : ComparisonGerm x X c)
    {b d : GL n ℂ} (hb : IsRationalPoint ℚ b) {f : (ι → ℂ) → Matrix n n ℂ}
    (hf : NashAt x f) (hd : f x = d.val) :
    ComparisonGerm x (X.changeFrames b d) (fun y => f y * c y * (b⁻¹).val)
  persists {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {X : RSys (aclQ x) HT n} {c} (h : ComparisonGerm x X c) :
    ∀ᶠ σ : GalC in galNear (aclQ x), ∃ Y : RSys (aclQ (σ ∘ x)) HT n,
      IsConjugateRealization σ X Y ∧ ComparisonGerm (σ ∘ x) Y c ∧ Y.mt id = X.mt id ∧ X.bridge Y σ ∈ X.mt id
  eventuallyEq {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {X : RSys (aclQ x) HT n} {c d} (h : ComparisonGerm x X c) (h' : ComparisonGerm x X d)
    (hx : AlgebraicIndependent ℚ x) :
    c =ᶠ[𝓝 x] d
  torsor_nash {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {X : RSys (aclQ x) HT n} {c} (h : ComparisonGerm x X c) (hx : AlgebraicIndependent ℚ x) :
    ∃ r : (ι → ℂ) → Matrix n n ℂ, NashAt x r ∧ IsUnit (r x) ∧
      ∀ᶠ y in 𝓝 x, ∃ g ∈ X.mt id, (r y)⁻¹ * c y = g.val
  hom_nash {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {m : Type} [DecidableEq m] [Fintype m]
    {X : RSys (aclQ x) HT n} {Y : RSys (aclQ x) HT m}
    {c d} (h : ComparisonGerm x X c) (h' : ComparisonGerm x Y d) (hx : AlgebraicIndependent ℚ x)
    {f} (hf : X.IsHom Y f) :
    NashAt x (fun y => d y * f * (c y)⁻¹)
  subquotient_explicit {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {m : Type} [DecidableEq m] [Fintype m]
    {X : RSys (aclQ x) HT n} {Y : RSys (aclQ x) HT m}
    {d} (h : ComparisonGerm x Y d) (hx : AlgebraicIndependent ℚ x)
    (hs : X.Subquotient Y) :
    ∃ (f : (ι → ℂ) → Matrix n m ℂ) (b : Matrix m n ℂ),
      NashAt x f ∧ IsRationalPoint ℚ b ∧ ComparisonGerm x X (fun y => f y * d y * b)

namespace ComparisonGerm

export ComparisonGermTheory (congr pull changeFrames persists eventuallyEq torsor_nash hom_nash
  subquotient_explicit)

variable [ComparisonGermTheory] {ι : Type} [Fintype ι] {x : ι → ℂ}
variable {n : Type} [DecidableEq n] [Fintype n] {m : Type} [DecidableEq m] [Fintype m]
variable {X : RSys (aclQ x) HT n} {Y : RSys (aclQ x) HT m}
variable {c : (ι → ℂ) → Matrix n n ℂ} {d : (ι → ℂ) → Matrix m m ℂ}

theorem persists_all (h : ComparisonGerm x X c) :
    ∀ᶠ σ : GalC in galNear (aclQ x), ∀ Y : RSys (aclQ (σ ∘ x)) HT n,
      IsConjugateRealization σ X Y → c (σ ∘ x) = Y.P.val →
      ComparisonGerm (σ ∘ x) Y c ∧ Y.mt id = X.mt id ∧ X.bridge Y σ ∈ X.mt id := by
  filter_upwards [h.persists]
  rintro σ ⟨Y,ht,hi,hm,hb⟩ Z ht' he
  obtain rfl : Y = Z := ht.unique ht' (Units.ext (hi.value.symm.trans he))
  exact ⟨hi,hm,hb⟩

/-- Comparison on a subquotient as a sandwich. (Apply also to duals
to obtain a similar formula for the inverse.) -/
theorem subquotient_formula (h : ComparisonGerm x X c) (h' : ComparisonGerm x Y d)
    (hx : AlgebraicIndependent ℚ x) (hs : X.Subquotient Y) :
    ∃ (f : (ι → ℂ) → Matrix n m ℂ) (b : Matrix m n ℂ),
      NashAt x f ∧ IsRationalPoint ℚ b ∧ ∀ᶠ y in 𝓝 x, c y = f y * d y * b := by
  obtain ⟨f,b,hf,hb,hi⟩ := h'.subquotient_explicit hx hs
  exact ⟨f,b,hf,hb,h.eventuallyEq hi hx⟩

theorem generatedBy (h : ComparisonGerm x Y d) (hx : AlgebraicIndependent ℚ x) (hg : X.GeneratedBy Y) :
    ∃ c, ComparisonGerm x X c := by
  obtain ⟨e,he⟩ := hg
  obtain ⟨_,_,_,_,hi⟩ := (h.eval e).subquotient_explicit hx he
  exact ⟨_,hi⟩

end ComparisonGerm

/-! ## Matching analytic germs -/

/-- Baire matching: an analytic function taking geometric comparison
values at nearby conjugate points is in fact an interpolant for a
geometric system at the point. -/
class GeometricGermMatching : Prop where
  exists_comparison_germ_galNear {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {c : (ι → ℂ) → Matrix n n ℂ} (ha : AnalyticAt ℂ c x)
    (h : ∀ᶠ σ : GalC in galNear (aclQ x), ∃ Y : RSys (aclQ (σ ∘ x)) HT n,
      GeometricSystem _ Y ∧ c (σ ∘ x) = Y.P.val) :
    ∃ X, ComparisonGerm x X c

export GeometricGermMatching (exists_comparison_germ_galNear)

end OAI.NumberTheory.Transcendence.IteratedPeriods
