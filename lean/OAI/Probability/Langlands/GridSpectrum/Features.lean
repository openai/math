module
public import Mathlib.MeasureTheory.Integral.Prod

public import OAI.Probability.Langlands.GridSpectrum.Spectral
public import OAI.Probability.Langlands.GridSpectrum.Representation
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Row feature map of a stable bit representation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace OAI.Probability.Langlands.GridSpectrum

open scoped RealInnerProductSpace
open InnerProductSpace

def num (b : Bool) : ℝ := cond b 1 0

@[fun_prop] lemma mnum : Measurable num := measurable_of_finite _

def Reads (a b : ℕ → Bool) (r : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, num (a i) * num (b i))
    atTop (𝓝 r)

lemma mReads {A : Type*} [MeasurableSpace A] {a b : A → ℕ → Bool} {f : A → ℝ}
    (ma : Measurable a) (mb : Measurable b) (mf : Measurable f) :
    MeasurableSet {x | Reads (a x) (b x) (f x)} :=
  measurableSet_tendsto_fun (by fun_prop) mf

namespace Rep
variable (r : Rep)

attribute [local fun_prop] mb

def ν := r.P.map (Y 0)
instance : IsProbabilityMeasure r.ν :=
  (Measure.isProbabilityMeasure_map_iff (mY 0).aemeasurable).mpr inferInstance

abbrev H := Lp ℝ 2 r.ν

scoped instance : SecondCountableTopology (r.H) := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

scoped instance : MeasurableSpace (r.H) := borel _
scoped instance : BorelSpace (r.H) := ⟨rfl⟩

lemma num_bound (b : Bool) : ‖num b‖ ≤ 1 := by cases b <;> simp [num]

lemma mem_feature (x : Label) : MemLp (fun y ↦ num (r.b (x,y))) 2 r.ν :=
  .of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) 1 (.of_forall fun _ ↦ num_bound _)

def F (x : Label) : r.H := (r.mem_feature x).toLp _

lemma coe_F (x : Label) : ∀ᵐ y ∂r.ν, r.F x y = num (r.b (x,y)) :=
  (r.mem_feature x).coeFn_toLp

@[fun_prop] lemma mF : Measurable r.F := by
  let g (v : r.H) (n : ℕ) := ⟪v,TopologicalSpace.denseSeq (r.H) n⟫
  have emb : MeasurableEmbedding g := by
    refine Measurable.measurableEmbedding (by unfold g; fun_prop) (fun x y e ↦ ?_)
    refine ext_inner_right ℝ (congrFun ?_)
    exact (TopologicalSpace.denseRange_denseSeq (r.H)).equalizer (by fun_prop) (by fun_prop) e
  suffices h : ∀ v : r.H, Measurable (fun x ↦ ⟪r.F x,v⟫) from
    emb.measurable_comp_iff.mp (Measurable.of_eval (fun _ ↦ h _))
  intro v
  have e (x) : ⟪r.F x,v⟫ = ∫ y, ⟪num (r.b (x,y)),v y⟫ ∂r.ν := by
    rw [L2.inner_def]
    apply integral_congr_ae; filter_upwards [r.coe_F x] with y hy; rw [hy]
  simp only [e]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  have mv := (Lp.stronglyMeasurable v).measurable
  unfold Function.uncurry
  fun_prop

def pairVal (x z y : Label) := num (r.b (x,y)) * num (r.b (z,y))

lemma mpairVal (x z) : Measurable (r.pairVal x z) := by unfold pairVal; fun_prop

lemma boundPair (x z y) : ‖r.pairVal x z y‖ ≤ 1 := by
  rw [pairVal,norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (num_bound _)).trans (num_bound _)

lemma F_inner (x z : Label) : ⟪r.F x,r.F z⟫ = ∫ y, r.pairVal x z y ∂r.ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [r.coe_F x, r.coe_F z] with y hx hz
  rw [hx,hz]
  simp [pairVal,mul_comm]

lemma norm_F (x : Label) : ‖r.F x‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, r.F_inner]
  apply (le_abs_self _).trans
  simpa using norm_integral_le_of_norm_le_const
    (μ := r.ν) (.of_forall (r.boundPair x x))

lemma lift {p : (ℕ → Label) × (ℕ → Label) → Prop}
    (m : MeasurableSet {z | p z})
    (h : ∀ x, ∀ᵐ s ∂r.P, p (x, cols s)) : ∀ᵐ s ∂r.P, p (rows s, cols s) := by
  rw [← ae_map_iff (mrows.prodMk mcols).aemeasurable m,
    r.indep.map_prod_eq_prod_map_map mrows.aemeasurable mcols.aemeasurable,
    Measure.ae_prod_iff_ae_ae m]
  exact .of_forall fun x ↦ (ae_map_iff mcols.aemeasurable
    (measurable_prodMk_left m)).mpr (h x)

def row (i : ℕ) := r.F ∘ X i

@[fun_prop] lemma mrow (i : ℕ) : Measurable (r.row i) := r.mF.comp (mX i)

lemma norm_row (i : ℕ) (s : Ω) : ‖r.row i s‖ ≤ 1 := r.norm_F _

lemma reads (col : ℕ ↪ ℕ) (i j : ℕ) :
    ∀ᵐ s ∂r.P, Reads (fun k ↦ bitsOf r.b s i (col k)) (fun k ↦ bitsOf r.b s j (col k))
      ⟪r.row i s,r.row j s⟫ := by
  refine r.lift (p := fun z ↦ Reads (fun k ↦ r.b (z.1 i,z.2 (col k)))
    (fun k ↦ r.b (z.1 j,z.2 (col k))) ⟪r.F (z.1 i),r.F (z.1 j)⟫)
    (mReads (by fun_prop) (by fun_prop) (by fun_prop)) (fun x ↦ ?_)
  simp only [r.F_inner]
  exact strong (fun k ↦ ⟨mY (col k),r.ey _⟩) (fun _ _ h ↦ r.py (col.injective.ne h))
    (r.mpairVal (x i) (x j))
    (Integrable.of_bound (r.mpairVal _ _).aestronglyMeasurable 1 (.of_forall (r.boundPair _ _)))

lemma faith (i j : ℕ) :
    ∀ᵐ s ∂r.P, r.row i s = r.row j s → bitsOf r.b s i 0 = bitsOf r.b s j 0 := by
  refine r.lift (p := fun z ↦ r.F (z.1 i) = r.F (z.1 j) →
    r.b (z.1 i,z.2 0) = r.b (z.1 j,z.2 0))
    ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).imp
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))) (fun x ↦ ?_)
  refine ae_of_ae_map (mY 0).aemeasurable
    (p := fun y ↦ r.F (x i) = r.F (x j) → r.b (x i,y) = r.b (x j,y)) ?_
  change ∀ᵐ y ∂r.ν, _
  filter_upwards [r.coe_F (x i),r.coe_F (x j)] with y hi hj e
  rw [e,hj] at hi
  revert hi
  cases r.b (x i,y) <;> cases r.b (x j,y) <;> simp [num]

def ρ := r.P.map (r.row 0)

instance : IsProbabilityMeasure r.ρ :=
  (Measure.isProbabilityMeasure_map_iff (r.mrow 0).aemeasurable).mpr inferInstance

lemma mp (i) : MeasurePreserving (r.row i) r.P r.ρ := by
  refine ⟨r.mrow _,?_⟩
  rw [ρ,row,row,← Measure.map_map r.mF (mX _),← Measure.map_map r.mF (mX _),r.ex]

lemma row_indep {i j} (h : i ≠ j) : IndepFun (r.row i) (r.row j) r.P :=
  (r.px h).comp r.mF r.mF

lemma ae_pair {i j} (h : i ≠ j) {p : r.H × r.H → Prop} (m : MeasurableSet {z | p z}) :
    (∀ᵐ s ∂r.P, p (r.row i s, r.row j s)) ↔ ∀ᵐ z ∂r.ρ.prod r.ρ, p z := by
  rw [← ae_map_iff ((r.mrow i).prodMk (r.mrow j)).aemeasurable m,
    (r.row_indep h).map_prod_eq_prod_map_map (r.mrow _).aemeasurable (r.mrow _).aemeasurable,
    (r.mp i).map_eq,(r.mp j).map_eq]

lemma int_outer : Integrable outer r.ρ :=
  integrable_outer ((ae_map_iff (r.mrow 0).aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)).mpr (.of_forall (r.norm_row 0)))

def Q := momentOp r.ρ

lemma empirical (k : ℕ ↪ ℕ) :
    ∀ᵐ s ∂r.P, Empirical r.Q (fun i ↦ r.row (k i) s) :=
  ae_empirical r.int_outer (fun i ↦ r.mp (k i))
    (fun _ _ h ↦ r.row_indep (k.injective.ne h))

lemma compact_Q : IsCompactOperator r.Q := by
  obtain ⟨s,h⟩ := (r.empirical (Function.Embedding.refl _)).exists
  exact h.compact

lemma mode (hv : 0 < r.law {b | b 0 0 ≠ b 1 0}) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ v ∈ eig r.Q c,
      ¬ ∀ᵐ p ∂r.ρ.prod r.ρ, ⟪v,p.1⟫ = ⟪v,p.2⟫ := by
  refine detect_mode r.int_outer r.compact_Q (fun h ↦ hv.ne' ?_)
  change ∀ᵐ b ∂r.law, b 0 0 = b 1 0
  rw [law,ae_map_iff (measurable_bitsOf r.mb).aemeasurable
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  have e := (r.ae_pair zero_ne_one (measurableSet_eq_fun measurable_fst measurable_snd)).mpr h
  filter_upwards [e,r.faith 0 1] with s es hs
  exact hs es

end Rep
end OAI.Probability.Langlands.GridSpectrum
