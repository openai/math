module

import Mathlib.Topology.Algebra.Group.Units
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Exhaust
public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis
import OAI.NumberTheory.Transcendence.Groups.Representation.Weight

/-!
# Filtrations and growth along a cocharacter

One characterization of the filtration of a cocharacter: a vector has
index at least i if the orbit times `t^(-i)` converges. This makes transparent why
the filtration transports under the `HasFilterLimit` relation of the earlier file.
-/

@[expose] public noncomputable section

open Matrix Filter Topology

namespace OAI.NumberTheory.Transcendence.Groups

variable {n : Type} [DecidableEq n] [Fintype n]

open MHS

/-- Growth condition expressing membership in (descending) filtration. -/
def GrowthFil (f : ℂˣ →* GL n ℂ) (i : ℤ) (v : n → ℂ) : Prop :=
  ∃ w, Tendsto (fun t : ℂˣ => (t : ℂ)^(-i) • ((f t).val *ᵥ v)) toZero (𝓝 w)

variable {μ f : ℂˣ →* GL n ℂ} {g : GL n ℂ}

lemma HasFilterLimit.symm (h : HasFilterLimit μ f g) :
    HasFilterLimit f μ g⁻¹ := by
  obtain ⟨w,h⟩ := h
  refine ⟨w⁻¹, ?_⟩
  simpa [mul_assoc] using h.inv

omit [DecidableEq n] in
private lemma tendsto_mulVec
    {A : ℂˣ → Matrix n n ℂ} {v : ℂˣ → n → ℂ} {a x}
    (ha : Tendsto A toZero (𝓝 a)) (hx : Tendsto v toZero (𝓝 x)) :
    Tendsto (fun t => A t *ᵥ v t) toZero (𝓝 (a *ᵥ x)) :=
  ((continuous_fst.matrix_mulVec continuous_snd).tendsto (a,x)).comp (ha.prodMk_nhds hx)

lemma HasFilterLimit.growthFil (h : HasFilterLimit μ f g)
    {i v} (hv : GrowthFil f i v) : GrowthFil μ i (g.val *ᵥ v) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨x, hx⟩ := hv
  have hmat : Tendsto (fun t => (μ t * g * f t⁻¹).val) toZero (𝓝 w.val) :=
    (Units.continuous_val.tendsto w).comp hw
  refine ⟨w.val *ᵥ x, (tendsto_mulVec hmat hx).congr fun t => ?_⟩
  rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec,
    ← Units.val_mul, ← Units.val_mul, map_inv, inv_mul_cancel_right]

lemma HasFilterLimit.growthFil_iff (h : HasFilterLimit μ f g) (i v) :
    GrowthFil μ i (g.val *ᵥ v) ↔ GrowthFil f i v :=
  ⟨fun hv => by simpa only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mulVec] using h.symm.growthFil hv, h.growthFil⟩

lemma HasFilterLimit.of_conjugate (h : ∀ t, μ t = g * f t * g⁻¹) :
    HasFilterLimit μ f g := by
  refine ⟨g, ?_⟩
  simp [h]

private lemma growth_weightDiag_zero {w : n → ℤ} {i v}
    (hv : GrowthFil (weightDiag w) i v) {j} (hj : w j < i) :
    v j = 0 := by
  obtain ⟨x,hx⟩ := hv
  have h := (zpow_toZero (sub_pos.mpr hj)).mul (tendsto_pi_nhds.mp hx j)
  rw [zero_mul] at h
  symm; apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr fun t => ?_
  rw [weightDiag_val, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
    Units.val_zpow_eq_zpow_val, ← mul_assoc, ← zpow_add₀ t.ne_zero,
    ← mul_assoc, ← zpow_add₀ t.ne_zero]
  simp [sub_eq_add_neg, add_assoc]

variable (w : n → ℤ) (b : GL n ℂ)

/-- Column span for weights at least i. -/
def weightedBasisFil (i : ℤ) : Submodule ℂ (n → ℂ) :=
  Submodule.span ℂ (b.val.col '' {j | i ≤ w j})

lemma weightedBasisFil_le {i : ℤ} {S : Submodule ℂ (n → ℂ)}
    (h : ∀ j, i ≤ w j → b.val.col j ∈ S) :
    weightedBasisFil w b i ≤ S :=
  Submodule.span_le.mpr (by rintro _ ⟨j,hj,rfl⟩; exact h j hj)

lemma weightedBasisFil_le_weightFiltration (i) :
    weightedBasisFil w b i ≤ weightFiltration (weightedBasisHom w b) i := by
  apply weightedBasisFil_le
  intro j hj
  exact Submodule.subset_span ⟨_, hj, fun _ => by rw [weightedBasisHom_mulVec_col]; simp⟩

lemma glCol_sum (v : n → ℂ) :
    ∑ j, (b⁻¹.val *ᵥ v) j • b.val.col j = v := by
  calc
    _ = b.val *ᵥ (b⁻¹.val *ᵥ v) := by
      ext k
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = v := by rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mulVec]

lemma top_of_cols (S : Submodule ℂ (n → ℂ)) (h : ∀ j, b.val.col j ∈ S) :
    S = ⊤ := by
  refine top_unique fun v _ => ?_
  rw [← glCol_sum b v]
  exact S.sum_mem fun j _ => S.smul_mem _ (h j)

lemma weightedBasisFil_mem_col (i j) (hj : i ≤ w j) :
    b.val.col j ∈ weightedBasisFil w b i :=
  Submodule.subset_span ⟨j, hj, rfl⟩

lemma weightedBasisFil_mem_iff (i v) :
    v ∈ weightedBasisFil w b i ↔
    ∀ j, w j < i → (b⁻¹.val *ᵥ v) j = 0 := by
  constructor
  · intro hv j hj
    have h : HasFilterLimit (weightedBasisHom w b) (weightDiag w) b :=
      .of_conjugate (weightedBasisHom_apply w b)
    exact growth_weightDiag_zero (h.symm.growthFil
      (weightFiltration_limit _ _ (weightedBasisFil_le_weightFiltration _ _ _ hv))) hj
  · intro hv
    rw [← glCol_sum b v]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    rcases lt_or_ge (w j) i with hj|hj
    · rw [hv j hj, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (weightedBasisFil_mem_col _ _ _ _ hj)

lemma growth_weightedBasisHom (i v) :
    GrowthFil (weightedBasisHom w b) i v ↔ v ∈ weightedBasisFil w b i := by
  refine ⟨fun hv => (weightedBasisFil_mem_iff ..).mpr ?_,
    fun h => weightFiltration_limit _ _ (weightedBasisFil_le_weightFiltration _ _ _ h)⟩
  have h : HasFilterLimit (weightedBasisHom w b) (weightDiag w) b :=
    .of_conjugate (weightedBasisHom_apply w b)
  exact fun _ hj => growth_weightDiag_zero (h.symm.growthFil hv) hj

lemma weightedBasisFil_eq_weightFiltration (i) :
    weightedBasisFil w b i = weightFiltration (weightedBasisHom w b) i :=
  le_antisymm (weightedBasisFil_le_weightFiltration ..) fun _ hv =>
    (growth_weightedBasisHom ..).mp (weightFiltration_limit _ _ hv)

lemma weightedBasisFil_mul_iff (p : GL n ℂ) (i v) :
    v ∈ weightedBasisFil w (p * b) i ↔ p⁻¹.val *ᵥ v ∈ weightedBasisFil w b i := by
  simp only [weightedBasisFil_mem_iff, mulVec_mulVec, _root_.mul_inv_rev, Units.val_mul]

lemma HasFilterLimit.of_cols
    (he : ∀ t, (μ t).val.det = (weightedBasisHom w b t).val.det)
    (h : ∀ j, g.val *ᵥ b.val.col j ∈ weightFiltration μ (w j)) :
    HasFilterLimit μ (weightedBasisHom w b) g := by
  apply HasFilterLimit.of_filtered (d := 1) Nat.one_pos (by simpa)
  apply top_of_cols b
  intro j
  exact Submodule.subset_span
    ⟨w j, fun _ => by rw [weightedBasisHom_mulVec_col]; simp, h j⟩

lemma glCols_of_iSup {κ : Type*} (U : κ → Submodule ℂ (n → ℂ))
    (h : (⨆ i, U i) = ⊤) :
    ∃ (b : GL n ℂ) (w : n → κ), ∀ i, b.val.col i ∈ U (w i) := by
  let b₀ := Pi.basisFun ℂ n
  obtain ⟨c, w, hw⟩ := exists_basis_of_iSup U h b₀
  let g : GL n ℂ :=
    ⟨b₀.toMatrix c, c.toMatrix b₀,
      by rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self],
      by rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]⟩
  refine ⟨g,w,fun i => ?_⟩
  have e : g.val.col i = c i := by
    ext j
    change b₀.toMatrix c j i = _
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  rw [e]
  exact hw i

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}

/-- A coordinate eigenbasis for the first cocharacter (specified by equations
even when we have not bundled it as a homomorphism). -/
def IsMuBasis (X : RSys K I n) (h : HT → I) (w : n → ℤ) (b : GL n ℂ) : Prop :=
  ∀ t, X.T (h (t,1)) = weightedBasisHom w b t

variable {X : RSys K I n} {h : HT → I}

lemma Exhausts.exists_basis_fil (hx : X.Exhausts h) :
    ∃ w b, X.IsMuBasis h w b ∧ ∀ i, b.val.col i ∈ X.F h (w i) := by
  obtain ⟨b,w,hw⟩ := glCols_of_iSup (X.hodgePiece h) hx
  refine ⟨fun i => (w i).1, b, fun t => (eq_weightedBasisHom_iff ..).mpr (fun i => ?_),
    fun i => X.hodgePiece_le_F h (w i) (hw i)⟩
  rw [mem_hodgePiece.mp (hw i)]
  simp [hodgeChar_apply]

lemma Exhausts.exists_basis (hx : X.Exhausts h) :
    ∃ w b, X.IsMuBasis h w b := by
  obtain ⟨w,b,h,_⟩ := hx.exists_basis_fil
  exact ⟨w,b,h⟩

lemma Exhausts.growth_iff (hx : X.Exhausts h)
    (hμ : ∀ t, μ t = X.T (h (t,1))) (i v) :
    GrowthFil μ i v ↔ v ∈ X.F h i := by
  refine ⟨?_, fun hv => weightFiltration_limit _ _ (X.F_le_weightFiltration h hμ _ hv)⟩
  obtain ⟨w,b,he,hb⟩ := hx.exists_basis_fil
  rw [show μ = weightedBasisHom w b from MonoidHom.ext (fun t => (hμ t).trans (he t)),
    growth_weightedBasisHom]
  exact fun hv => weightedBasisFil_le _ _ (fun j hj => X.anti_F h hj (hb j)) hv

lemma Exhausts.f_eq_weightFiltration (hx : X.Exhausts h)
    (hμ : ∀ t, μ t = X.T (h (t,1))) (i) :
    X.F h i = weightFiltration μ i := by
  exact le_antisymm (X.F_le_weightFiltration h hμ _) (fun _ hv =>
    (hx.growth_iff hμ ..).mp (weightFiltration_limit _ _ hv))

lemma mem_FdR_iff (i v) :
    v ∈ X.FdR h i ↔ X.P⁻¹.val *ᵥ v ∈ X.F h i := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    change X.P⁻¹.val *ᵥ (X.P.val *ᵥ u) ∈ _
    rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  · intro hv
    refine ⟨_, hv, ?_⟩
    change X.P.val *ᵥ (X.P⁻¹.val *ᵥ v) = v
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

/-- An invertible-limit certificate transports the filtration (not only the
cocharacter class). -/
lemma Exhausts.fdr_of_limit (hx : X.Exhausts h)
    (hμ : ∀ t, μ t = X.T (h (t,1))) (p : GL n ℂ)
    (hl : HasFilterLimit μ (weightedBasisHom w b) (X.P⁻¹ * p)) (i) :
    X.FdR h i = weightedBasisFil w (p * b) i := by
  ext v
  rw [mem_FdR_iff, weightedBasisFil_mul_iff,
    ← growth_weightedBasisHom, ← hl.growthFil_iff, mulVec_mulVec,
    ← Units.val_mul, mul_inv_cancel_right, hx.growth_iff hμ]

lemma Exhausts.fdr_of_isMuBasis (hx : X.Exhausts h)
    (he : X.IsMuBasis h w b) (i) :
    X.FdR h i = weightedBasisFil w (X.P * b) i :=
  hx.fdr_of_limit w b (fun t => (he t).symm) _ (.of_conjugate (by simp)) _

/-- Construct the certificate from a one-sided test on the columns
when determinants match. -/
lemma fdr_limit_of_cols (hμ : ∀ t, μ t = X.T (h (t,1))) (p : GL n ℂ)
    (he : ∀ t, (μ t).val.det = (weightedBasisHom w b t).val.det)
    (hc : ∀ i, (p * b).val.col i ∈ X.FdR h (w i)) :
    HasFilterLimit μ (weightedBasisHom w b) (X.P⁻¹ * p) := by
  apply HasFilterLimit.of_cols w b he
  intro j
  apply X.F_le_weightFiltration h hμ
  rw [Units.val_mul, ← mulVec_mulVec]
  exact (mem_FdR_iff _ _).mp (hc j)

end RSys

/-- Interface to mixed Hodge theory: exhaustion by character spaces and
descent of the extracted filtration. -/
class HodgeSumMHS : Prop where
  exhausts {n : Type} [DecidableEq n] [Fintype n]
    {K : IntermediateField ℚ ℂ} {I : Type} {X : RSys K I n} {h : HT → I}
    (hx : X.IsMHS h) : X.Exhausts h
  defined {n : Type} [DecidableEq n] [Fintype n]
    {K : IntermediateField ℚ ℂ} {I : Type} {X : RSys K I n} {h : HT → I}
    (hx : X.IsMHS h) (i : ℤ) : DefinedOver K (SetLike.coe (X.FdR h i))

end OAI.NumberTheory.Transcendence.Groups
