module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Enrich
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Valuation
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Langlands.ED.Pairing

/-!
# Explaining the columns

On a split edge, pair-cost identities admit a rigid model for every
valued partner. The common linear map is not yet known to be an isometry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory Filter Set
open scoped Ac Topology

attribute [local instance] rankCC heightInner

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {R : Arith} [R.Full] {P : R.B} {s : Scalar R}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V]
  {r : Label (P ⊗ₒ P) (Rotation V)} {u : Label P (Rotation V)}
  {F : Test P d V} {B : Test P d' V}
  {e : V →L[ℝ] s.H}

abbrev Swatch (d V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  (d → V) × Rotation V

/-- Valuation of enriched unary label. -/
abbrev Colors (s : Scalar R) (u : Label P (Rotation V)) (F : Test P d V) :=
  Valuation s F.full (F.color u)

/-- A compactly supported color law. -/
def Tight (μ : Measure (Swatch d V)) : Prop :=
  ∃ K, IsCompact K ∧ ∀ᵐ a ∂μ, a ∈ K

def row (x : d → ℤ) (i : d) : ℂ := x i
def mark (x : d → ℤ) (i : d) : ℝ := x i


/-- Real marks to complex marks. -/
def realMark : (d → ℝ) →ₗ[ℝ] d → ℂ where
  toFun x i := x i
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp [Complex.real_smul]

omit [Division] [Fintype d] in
theorem realMark_mark (x : d → ℤ) : realMark (mark x) = row x := by
  funext; simp [realMark, mark, row]

def coherent (v : Colors s u F) (e : V →L[ℝ] s.H) (a : Swatch d V) : Prop :=
  ∀ x, v.vec a (realMark x) = e (sample a x)

/-- Interpretation of the unary densities. -/
def Reads (v : Colors s u F) (e : V →L[ℝ] s.H) : Prop :=
  ∀ᵐ a ∂(F.color u).law,
    coherent v e a ∧ ∀ x, v.dprice (row x) a = ‖e (sample a (mark x))‖ ^ 2

/-- A model after splitting. -/
structure Model (s : Scalar R) (u : Label P (Rotation V)) (F : Test P d V)
    (e : V →L[ℝ] s.H) : Prop where
  tight : Tight (F.color u).law
  neutral : Bundle.Neutral (F.full 0)
  reads : ∃ v : Colors s u F, Reads v e

omit [Division] in
theorem Tight.memLp {μ : Measure (Swatch d V)} [IsFiniteMeasure μ] (h : Tight μ)
    {H : Type*} [NormedAddCommGroup H] {f : Swatch d V → H}
    (hf : Continuous f) (p) : MemLp f p μ := by
  obtain ⟨K,hk,ha⟩ := h
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (ha.mono hC)


namespace Setting

variable (K : Setting s r u)

include K in
theorem fst (h : F.Valid s r) :
    MeasurePreserving Prod.fst (F.color u).law F.m.law :=
  ⟨measurable_fst, (K.law_left h).symm⟩

include K

theorem tight (h : Partner s r F B) : Tight (F.color u).law := by
  obtain ⟨D,hd,hD⟩ := h.compact
  exact ⟨_, hd.prod isCompact_univ,
    ((K.fst h.valid).quasiMeasurePreserving.ae hD).mono (fun _ ha => ⟨ha,trivial⟩)⟩

theorem surj (h : Reference s r F) : ∀ᵐ a ∂(F.color u).law, Function.Surjective (sample a) :=
  ((K.fst h.valid).quasiMeasurePreserving.ae h.spans).mono (fun _ ha => sample_surjective ha)

variable [PencilExtension.{0}] [Division.Laws]

theorem colors (h : F.Valid s r) : Nonempty (Colors s u F) :=
  Valuation.exists_valuation K.valid (K.full h) (K.paints h)

end Setting


/-- Observed relative lengths. -/
def seenCost (x : d → ℝ) (y : d' → ℝ) (p : ((d → V) × (d' → V)) × Rotation V) : ℝ :=
  ‖rowEval p.1.1 x + p.2 (rowEval p.1.2 y)‖ ^ 2

omit [Division] in
theorem measurable_cost (x : d → ℝ) (y : d' → ℝ) :
    Measurable (seenCost (V := V) x y) := by
  apply Continuous.measurable
  unfold seenCost
  refine Continuous.pow (Continuous.norm (Continuous.add (by fun_prop) ?_)) _
  exact (Rotation.continuous_clm.comp continuous_snd).clm_apply
    (continuous_rowEval (by fun_prop) continuous_const)

omit [Division] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem seenCost_rel (x : d → ℝ) (y : d' → ℝ) (p : Swatch d V × Swatch d' V) :
    seenCost x y (rel p) = ‖sample p.1 x + sample p.2 y‖ ^ 2 :=
  congrArg (· ^ 2) (rel_norm ..)

namespace Setting
variable [PencilExtension.{0}] [Division.Laws]

section

local notation "μ" => Measure.prod (Meter.law (F.color u)) (Meter.law (B.color u))
local notation "price" => pairPrice s F.full B.full (Meter.pair (F.color u) (B.color u))

variable (K : Setting s r u) (h : Partner s r F B) (g : B.Valid s r)
include K h g


theorem price_int (x : d → ℤ) (y : d' → ℤ) {E} (he : MeasurableSet E) :
    let z := leftRow (row x) + rightRow (row y)
    (price z z (rel ⁻¹' E)).re =
    ∫ p in rel ⁻¹' E, ‖sample p.1 (mark x) + sample p.2 (mark y)‖ ^ 2 ∂μ := by
  intro z
  have ez : z = fun i => ((Sum.elim x y i : ℤ) : ℂ) := by
    funext i; cases i <;> simp [z,leftRow,rightRow,row]
  erw [← K.price_rel h.valid g z z he, ez, h.metric x y E he]
  have es : (fun p : ((d → V) × (d' → V)) × Rotation V =>
      ‖combo x p.1.1 + p.2 (combo y p.1.2)‖ ^ 2) =
      seenCost (mark x) (mark y) := by
    funext p; unfold seenCost mark; simp
  rw [es, K.law_rel h.valid g, setIntegral_map he
    (measurable_cost _ _).aestronglyMeasurable measurable_rel.aemeasurable]
  simp_rw [seenCost_rel]


theorem price_probe (x : d → ℤ) (j : (d' → ℤ) × ℕ) {E} (he : MeasurableSet E) :
    let z := leftRow (row x) + rightRow (realMark (probe j))
    (price z z (rel ⁻¹' E)).re =
    ∫ p in rel ⁻¹' E, ‖sample p.1 (mark x) + sample p.2 (probe j)‖ ^ 2 ∂μ := by
  obtain ⟨c,a,y,hx,hy⟩ : ∃ (c : ℝ) (a : d → ℤ) (y : d' → ℤ),
      mark x = c • mark a ∧ probe j = c • mark y := by
    obtain ⟨y,n⟩ := j
    by_cases hn : n = 0
    · subst n
      exact ⟨1,x,0,(one_smul _ _).symm, by funext; simp [probe,mark]⟩
    · refine ⟨(n : ℝ)⁻¹, fun i => n * x i, y, ?_, rfl⟩
      funext i
      simp [mark, hn]
  intro z
  have ez : z = (c : ℂ) • (leftRow (row a) + rightRow (row y)) := by
    unfold z
    rw [hy, ← realMark_mark x, hx, map_smul, map_smul, realMark_mark, realMark_mark]
    funext i
    cases i <;> simp [leftRow,rightRow,Complex.real_smul]
  obtain ⟨v⟩ := K.colors h.valid
  obtain ⟨w⟩ := K.colors g
  erw [ez, v.price_scale w, K.price_int h g a y he, hx, hy, ← integral_const_mul]
  simp_rw [map_smul, ← smul_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

end


variable (K : Setting s r u) (h : Partner s r F B) (hb : Reference s r B)
    (v : Colors s u F) (w : Colors s u B)

include K h hb

private theorem rigidRow (x : d → ℤ) :
    ∀ᵐ b ∂(B.color u).law, ∀ e : V →L[ℝ] s.H,
      (∀ y, ∃ z, sample b z = y ∧ w.vec b (realMark z) = e y) →
      ∀ᵐ a ∂(F.color u).law, v.vec a (row x) = e (sample a (mark x)) ∧
        v.dprice (row x) a - ‖v.vec a (row x)‖ ^ 2 = 0 := by
  let := v.prob
  let := w.prob
  refine rigidity denseRange_probe
    (fun b => continuous_sample continuous_const continuous_id)
    ?_ ((K.tight h).memLp (by fun_prop) _)
    (fun j => (K.tight hb.toPartner).memLp (by fun_prop) _)
    (v.memLp _) (fun _ => w.memLp _)
    ((v.dp _).sub (integrable_sq (v.memLp _))) ?_ measurable_rel ?_ ?_
  · intro b
    exact (w.vec b).continuous_of_finiteDimensional.comp
      realMark.continuous_of_finiteDimensional
  · filter_upwards [v.bound (row x)] with a ha
    exact sub_nonneg.mpr ha
  · intro j
    exact ⟨_, measurable_cost _ _, Eventually.of_forall (fun p => (seenCost_rel _ _ p).symm)⟩
  · intro j E he
    rw [← K.price_probe h hb.valid x j he]
    exact v.lower w _ _ _ (measurable_rel he)


private theorem rigid :
    ∀ᵐ b ∂(B.color u).law, ∀ e : V →L[ℝ] s.H,
      (∀ y, ∃ z, sample b z = y ∧ w.vec b (realMark z) = e y) → Reads v e := by
  filter_upwards [ae_all_iff.mpr (K.rigidRow h hb v w)] with b h0
  intro e he
  filter_upwards [ae_all_iff.mpr (fun x => h0 x e he)] with a ha
  constructor
  · let f := ((v.vec a).restrictScalars ℝ).comp realMark
    let g := e.toLinearMap.comp (sample a)
    change ∀ x, f x = g x
    have eq : f = g := by
      classical
      apply (Pi.basisFun ℝ d).ext
      intro i
      have hi : Pi.basisFun ℝ d i = mark (Pi.single i 1) := by
        funext j
        simp [mark, Pi.single_apply]
      rw [hi]
      change v.vec _ (realMark _) = _
      rw [realMark_mark]
      exact (ha _).1
    rw [eq]
    exact fun _ => rfl
  · intro x
    rw [← (ha x).1]
    exact sub_eq_zero.mp (ha x).2

theorem partner_model (m : Model s u B e) : Model s u F e := by
  obtain ⟨w,hw⟩ := m.reads
  let := w.prob
  obtain ⟨v⟩ := K.colors h.valid
  obtain ⟨b,hb',⟨coh,_⟩,sur⟩ :=
    ((K.rigid h hb v w).and (hw.and (K.surj hb))).exists
  refine ⟨K.tight h, h.neutral, v, hb' e ?_⟩
  rintro y
  obtain ⟨z,rfl⟩ := sur y
  exact ⟨z,rfl,coh z⟩


omit h in
theorem model : ∃ e, Model s u B e := by
  obtain ⟨w⟩ := K.colors hb.valid
  let := w.prob
  obtain ⟨b,hb',sur⟩ := ((K.rigid hb.toPartner hb w w).and (K.surj hb)).exists
  obtain ⟨l,hl⟩ := (sample b).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  let e := (((w.vec b).restrictScalars ℝ).comp (realMark.comp l)).toContinuousLinearMap
  refine ⟨e, K.tight hb.toPartner, hb.neutral, w, hb' e ?_⟩
  intro y
  exact ⟨l y, LinearMap.congr_fun hl y, rfl⟩

end Setting

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

