module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticHodgeFamilies
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticAlgebraicSelection

import OAI.NumberTheory.Transcendence.Groups.Hodge.ContinuousDimensions
import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeSplittingFrames
import OAI.NumberTheory.Transcendence.IteratedPeriods.JointDifferentials
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Analytic Hodge and weight filtrations

The constant-rank Hodge projectors give continuous frames on minor charts.
Coordinates of these frames are algebraic over the local parameter field, so
the frames are holomorphic. This gives analytic equations for the locus where
the Hodge action fixes a rational tensor.
-/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis OAI.Analysis.Nash Groups Matrix Set Filter Topology MatrixAnalytic
open scoped Matrix.Norms.Elementwise

variable {m n : Type} [Fintype m] [Fintype n]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {B : Type} [Fintype B] {t : E} {x : E → B → ℂ}

namespace Minor

open MatrixApprox

variable {p : Type} [Fintype p] [DecidableEq p]
variable (f : p → n) (g : p → m)

noncomputable def frame (A : Matrix n m ℂ) : Matrix n p ℂ :=
  A.submatrix id g * (A.submatrix f g)⁻¹

variable {f g} {A : Matrix n m ℂ}

lemma analyticAt_frame (h : (A.submatrix f g).det ≠ 0) :
    AnalyticAt ℂ (frame f g) A :=
  (analyticAt_id.matrix_submatrix id g).matrix_mul
    ((analyticAt_id.matrix_submatrix f g).matrix_inv
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)))

omit [Fintype n]

lemma mulVec_mem_range (w : p → ℂ) :
    frame f g A *ᵥ w ∈ A.mulVecLin.range := by
  rw [frame, ← mul_basisMap, Matrix.mul_assoc, ← mulVec_mulVec]
  exact ⟨_, rfl⟩

lemma mem_range_iff (h : (A.submatrix f g).det ≠ 0) (hr : A.rank ≤ Fintype.card p) (v : n → ℂ) :
    v ∈ A.mulVecLin.range ↔ frame f g A *ᵥ (v ∘ f) = v := by
  constructor
  · rintro ⟨w, rfl⟩
    change _ *ᵥ (A.submatrix f id *ᵥ w) = _
    rw [mulVec_mulVec, frame, skeleton hr h]
    rfl
  · intro e
    exact e ▸ mulVec_mem_range _

omit [Fintype m] in
lemma restrict_mulVec_frame (h : (A.submatrix f g).det ≠ 0) (w : p → ℂ) :
    (frame f g A *ᵥ w) ∘ f = w := by
  change (A.submatrix f g * (A.submatrix f g)⁻¹) *ᵥ w = _
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

lemma entry_mem_field {L : IntermediateField ℚ ℂ} (h : (A.submatrix f g).det ≠ 0)
    (hr : A.rank ≤ Fintype.card p)
    (hd : DefinedOver L (SetLike.coe A.mulVecLin.range))
    (i j) : frame f g A i j ∈ L := by
  let w : p → ℂ := Pi.single j (1 : ℂ)
  let v := frame f g A *ᵥ w
  have e : v i = frame f g A i j := by simp [v, w]
  rw [← e, ← isRationalPoint_iff_mem]
  intro σ hσ
  have m : σ ∘ v ∈ A.mulVecLin.range := hd σ hσ (mulVec_mem_range _)
  have s : (σ ∘ v) ∘ f = w := by
    rw [Function.comp_assoc, restrict_mulVec_frame h]
    ext k
    by_cases k = j <;> simp [w, *]
  have := (mem_range_iff h hr _).mp m
  rw [s] at this
  exact congrFun this.symm i

end Minor

/-- Locally a graph with analytic coefficients. -/
@[expose] def HasAnalyticFrame (D : E → Submodule ℂ (n → ℂ)) (t : E) : Prop :=
  ∃ (k : ℕ) (f : Fin k → n) (F : E → Matrix n (Fin k) ℂ),
    AnalyticAt ℂ F t ∧
    ∀ᶠ y in 𝓝 t,
      (∀ v, v ∈ D y ↔ F y *ᵥ (v ∘ f) = v) ∧
      (∀ w, (F y *ᵥ w) ∘ f = w)

omit [FiniteDimensional ℂ E] in
lemma HasAnalyticFrame.exists_analytic_equation {D : E → Submodule ℂ (n → ℂ)}
    (h : HasAnalyticFrame D t) {v : E → n → ℂ} (hv : AnalyticAt ℂ v t) :
    ∃ g : E → n → ℂ, AnalyticAt ℂ g t ∧
      ∀ᶠ y in 𝓝 t, v y ∈ D y ↔ g y = 0 := by
  obtain ⟨k, f, F, a, h⟩ := h
  have b : AnalyticAt ℂ (fun y => v y ∘ f) t :=
    analyticAt_pi_iff.mpr fun _ => hv.pi_apply _
  refine ⟨_, (a.matrix_mulVec b).sub hv, ?_⟩
  filter_upwards [h] with y h
  exact (h.1 _).trans sub_eq_zero.symm

theorem hasAnalyticFrame_of_matrix [Parametrization] [NashTheory]
    {D : E → Submodule ℂ (n → ℂ)}
    (hx : AnalyticAt ℂ x t)
    (hd : ∀ᶠ y in 𝓝 t,
      DefinedOver (aclQ (x y)) (SetLike.coe (D y)) ∧
      Module.finrank ℂ (D y) = Module.finrank ℂ (D t))
    (A : E → Matrix n m ℂ)
    (h : ∀ᶠ y in 𝓝 t, ContinuousAt A y ∧ (A y).mulVecLin.range = D y) :
    HasAnalyticFrame D t := by
  let k := (A t).rank
  obtain ⟨f, g, hfg⟩ := (le_rank_iff_minor (A t) k).mp le_rfl
  have hn : ∀ᶠ y in 𝓝 t, ((A y).submatrix f g).det ≠ 0 :=
    ((continuous_id.matrix_submatrix f g).matrix_det.continuousAt.comp
      h.self_of_nhds.1).eventually_ne hfg
  have hr : ∀ᶠ y in 𝓝 t, (A y).rank ≤ Fintype.card (Fin k) := by
    filter_upwards [h, hd] with y hy r
    rw [Fintype.card_fin]
    unfold k
    rw [Matrix.rank, Matrix.rank, h.self_of_nhds.2, hy.2, r.2]
  refine ⟨k, f, Minor.frame f g ∘ A, analyticAt_matrix_iff.mpr fun i j => ?_, ?_⟩
  · refine analyticAt_of_algebraic_selection hx ?_ ?_
    · filter_upwards [h, hn] with y hy n
      exact ((Minor.analyticAt_frame n).matrix_apply i j).continuousAt.comp hy.1
    · filter_upwards [h, hn, hr, hd] with y hy n r d
      exact Minor.entry_mem_field n r (hy.2 ▸ d.1) i j
  · filter_upwards [h, hn, hr] with y hy n r
    rw [← hy.2]
    exact ⟨Minor.mem_range_iff n r, Minor.restrict_mulVec_frame n⟩

variable [DecidableEq n]

namespace AnalyticHodgeFamily

variable {X : ∀ y, RSys (aclQ (x y)) HT n}

open Module

omit [FiniteDimensional ℂ E] in
lemma eventually_finrank_hodgeRegion_eq (h : AnalyticHodgeFamily x t X) :
    ∀ᶠ y in 𝓝 t, ∀ r, finrank ℂ (hodgeRegion (X y).T r) =
      finrank ℂ (hodgeRegion (X t).T r) := by
  obtain ⟨s, ⟨op, ht, con⟩, hs⟩ :=
    (LocallyConnectedSpace.open_connected_basis t).mem_iff.mp
      (h.action.and h.mixed)
  have := isPreconnected_iff_preconnectedSpace.mp con.isPreconnected
  have c : Continuous (fun y : s => (X y).T) :=
    continuous_iff_continuousAt.mpr fun y =>
      (hs y.property).1.comp continuous_subtype_val.continuousAt
  filter_upwards [op.mem_nhds ht] with y hy
  exact finrank_hodgeRegion_eq_of_continuous (U := fun y : s => (X y).T)
    (fun y => (hs y.property).2.exhausts)
    (fun a => Units.continuous_val.comp (continuous_pi_iff.mp c a))
    ⟨y, hy⟩ ⟨t, ht⟩

omit [FiniteDimensional ℂ E] in
lemma eventually_hodgeProjector_range (h : AnalyticHodgeFamily x t X) (r : Set (ℤ × ℤ)) :
    ∀ᶠ y in 𝓝 t,
      ContinuousAt (fun z => hodgeProjector (X z).T r) y ∧
      (hodgeProjector (X y).T r).mulVecLin.range = hodgeRegion (X y).T r := by
  obtain ⟨u, c, formula⟩ := exists_projector_formula n (hodgeSupport (X t).T) r
  have f : (fun y => hodgeProjector (X y).T r) =ᶠ[𝓝 t]
      (fun y => ∑ a ∈ u, c a • ((X y).T a).val) := by
    filter_upwards [h.mixed, h.eventually_finrank_hodgeRegion_eq] with y m e
    apply formula (X y).T m.exhausts
    intro i
    specialize e {i}
    rw [hodgeRegion_singleton, hodgeRegion_singleton] at e
    simp only [mem_hodgeSupport, ne_eq, ← Submodule.finrank_eq_zero, e, imp_self]
  filter_upwards [h.action, h.mixed, f.eventuallyEq_nhds] with y a m e
  have ex : Exhausts (X y).T := m.exhausts
  refine ⟨ContinuousAt.congr ?_ e.symm, le_antisymm ?_ ?_⟩
  · have : Continuous (fun τ : HodgeAction n => ∑ z ∈ u, c z • (τ z).val) := by fun_prop
    exact this.continuousAt.comp a
  · rintro _ ⟨w, rfl⟩
    exact ex.project_mem r w
  · exact fun w hw => ⟨w, hodgeProjector_of_mem hw⟩

section Flags

variable [Parametrization] [NashTheory]

lemma weight_hasAnalyticFrame (h : AnalyticHodgeFamily x t X) (w : ℤ) :
    HasAnalyticFrame (fun y => (X y).W id w) t := by
  let r : Set (ℤ × ℤ) := {i | i.1 + i.2 ≤ w}
  refine hasAnalyticFrame_of_matrix h.coord ?_ _ (h.eventually_hodgeProjector_range r)
  filter_upwards [h.mixed, h.eventually_finrank_hodgeRegion_eq] with y m e
  exact ⟨fun σ _ => m.defined_W w σ (.rat σ), e r⟩

lemma hodge_hasAnalyticFrame (h : AnalyticHodgeFamily x t X) (p : ℤ) :
    HasAnalyticFrame (fun y => (X y).FdR id p) t := by
  let r : Set (ℤ × ℤ) := {i | p ≤ i.1}
  refine hasAnalyticFrame_of_matrix h.coord ?_
    (fun y => (X y).P.val * hodgeProjector (X y).T r) ?_
  · filter_upwards [h.mixed, h.eventually_finrank_hodgeRegion_eq] with y m e
    refine ⟨m.defined_FdR p, ?_⟩
    rw [RSys.FdR, RSys.FdR, RSys.finrank_dRSub, RSys.finrank_dRSub]
    exact e r
  · filter_upwards [h.comparison.eventually_analyticAt, h.eventually_hodgeProjector_range r] with y a A
    have ac : ContinuousAt (fun z => (X z).P.val) y := a.continuousAt
    refine ⟨ac.mul A.1, ?_⟩
    rw [mulVecLin_mul, LinearMap.range_comp, A.2]
    rfl

theorem exists_analytic_tensorFixingLocus (h : AnalyticHodgeFamily x t X) {v : n → ℂ} (hv : IsRationalPoint ℚ v) :
    ∃ (k : ℕ) (f : E → Fin k → ℂ), AnalyticAt ℂ f t ∧
      ∀ᶠ y in 𝓝 t, (∀ z, ((X y).T z).val *ᵥ v = v) ↔ f y = 0 := by
  have av : AnalyticAt ℂ (fun _ => v) t := analyticAt_const
  obtain ⟨f, af, ef⟩ := (h.weight_hasAnalyticFrame 0).exists_analytic_equation av
  obtain ⟨g, ag, eg⟩ := (h.hodge_hasAnalyticFrame 0).exists_analytic_equation (h.comparison.matrix_mulVec av)
  let L := (finBasis ℂ ((n → ℂ) × (n → ℂ))).equivFun.toContinuousLinearEquiv
  refine ⟨_, _, (L.analyticAt _).comp (af.prod ag), ?_⟩
  filter_upwards [ef, eg, h.mixed] with y w F m
  have criterion := @MHS.isHodge_iff_action _ _ _ m.mhs v
  simp only [MHS.IsHodge, hv, true_and, m.mhs_action, m.mhs_W, m.mhs_F, id_eq] at criterion
  rw [← criterion, w, ← (X y).P_mem_dRSub]
  rw [RSys.FdR] at F
  rw [F, Function.comp_apply, map_eq_zero_iff L L.injective]
  exact Prod.mk_eq_zero.symm

end Flags

end AnalyticHodgeFamily

end OAI.NumberTheory.Transcendence.IteratedPeriods
