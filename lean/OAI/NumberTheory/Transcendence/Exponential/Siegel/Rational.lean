module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Darboux
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Cayley
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Rational linear algebra

Obtain rational Lie slices by centralizing rational matrices.
A useful test for rationality of a subspace is stability under
extracting arbitrary Hamel coordinates.

Also begin CM density: rational elements approximate any
compatible complex structure c; all such approximants sufficiently
close to c commute with some compatible complex structure near c.
Here it is crucial that both the approximants and the compatible
structures are taken in the Lie algebra. Use inverse function theorem
and Cayley transform.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Module

variable {m n p : Type*}

/-- A finite list of Hamel coordinates suffices on a finite family. -/
lemma finite_coords {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype n] (x : n → E) :
    ∃ (d : ℕ) (b : Fin d → E) (f : Fin d → Dual K E),
      ∀ j, ∑ i, f i (x j) • b i = x j := by
  let V := Submodule.span K (Set.range x)
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range x)
  obtain ⟨P, hP⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let b := Module.finBasis K V
  refine ⟨_, fun i => b i, fun i => (b.coord i).comp P, fun j => ?_⟩
  have he := congrArg V.subtype (b.sum_repr (P (x j)))
  rw [map_sum] at he
  exact he.trans (congrArg V.subtype (LinearMap.congr_fun hP
    (⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ : V)))

section

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Extract a scalar coordinate throughout a matrix. -/
def coeffMat (φ : Dual K E) (A : Matrix m n E) : Matrix m n E :=
  (A.map φ).map (algebraMap K E)

lemma coeffMat_apply (φ : Dual K E) (A : Matrix m n E) (i j) :
    coeffMat φ A i j = algebraMap K E (φ (A i j)) := rfl

lemma coeffMat_mul_left [Fintype n] (φ : Dual K E)
    (A : Matrix m n K) (B : Matrix n p E) :
    coeffMat φ (A.map (algebraMap K E) * B) =
      A.map (algebraMap K E) * coeffMat φ B := by
  ext
  simp [mul_apply, coeffMat_apply, ← Algebra.smul_def, smul_eq_mul, map_sum]

lemma coeffMat_mul_right [Fintype n] (φ : Dual K E)
    (A : Matrix m n E) (B : Matrix n p K) :
    coeffMat φ (A * B.map (algebraMap K E)) =
      coeffMat φ A * B.map (algebraMap K E) := by
  have h := congrArg transpose (coeffMat_mul_left φ Bᵀ Aᵀ)
  rw [transpose_mul] at h
  rw [show Bᵀ.map (algebraMap K E) = (B.map (algebraMap K E))ᵀ from rfl,
    ← transpose_mul, transpose_transpose] at h
  exact h

lemma coeffMat_smul (φ : Dual K E) (c : E) (A : Matrix m n E) :
    coeffMat φ (c • A) = coeffMat (φ.comp (LinearMap.mulLeft K c)) A := rfl

lemma coeffMat_base (φ : Dual K E) (A : Matrix m n K) :
    coeffMat φ (A.map (algebraMap K E)) =
      algebraMap K E (φ 1) • A.map (algebraMap K E) := by
  ext i j
  rw [coeffMat_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm, ← _root_.map_mul,
    ← smul_eq_mul, ← _root_.map_smul, Algebra.smul_def, mul_one]

def DefinedOver (K : Type*) [Field K] [Algebra K E] (V : Submodule E (Matrix m n E)) : Prop :=
  Submodule.span E
    {A | A ∈ V ∧ ∃ q : Matrix m n K, A = q.map (algebraMap K E)} = V

lemma DefinedOver.coeff {V : Submodule E (Matrix m n E)}
    (h : DefinedOver K V) {A} (hA : A ∈ V) : ∀ φ : Dual K E, coeffMat φ A ∈ V := by
  unfold DefinedOver at h
  rw [← h] at hA
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨hA, q, rfl⟩ := hA
    intro φ
    rw [coeffMat_base]
    exact V.smul_mem _ hA
  | zero =>
    intro φ
    rw [show coeffMat φ 0 = (0 : Matrix m n E) by ext; simp [coeffMat_apply]]
    exact V.zero_mem
  | add A B _ _ ha hb =>
    intro φ
    rw [show coeffMat φ (A + B) = coeffMat φ A + coeffMat φ B by ext; simp [coeffMat_apply]]
    exact V.add_mem (ha φ) (hb φ)
  | smul c A _ ha =>
    intro φ
    rw [coeffMat_smul]
    exact ha _

lemma definedOver [Fintype m] [Fintype n] {V : Submodule E (Matrix m n E)}
    (h : ∀ A ∈ V, ∀ φ : Dual K E, coeffMat φ A ∈ V) : DefinedOver K V := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ hx => hx.1)) ?_
  intro A hA
  obtain ⟨d, b, f, hf⟩ := finite_coords (K := K) (fun z : m × n => A z.1 z.2)
  have he : ∑ i, b i • coeffMat (f i) A = A := by
    ext j k
    simpa [Matrix.sum_apply, coeffMat_apply, Algebra.smul_def, smul_eq_mul, mul_comm] using hf (j, k)
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨h A hA (f i), A.map (f i), rfl⟩

end

lemma rx_add (A B : Matrix m n ℚ) : rx (A + B) = rx A + rx B := by
  ext; simp [rx]

lemma rx_neg (A : Matrix m n ℚ) : rx (-A) = -rx A := by
  ext; simp [rx]

lemma rx_smul (c : ℚ) (A : Matrix m n ℚ) : rx (c • A) = (c : ℝ) • rx A := by
  ext; simp [rx]

lemma rx_injective : Function.Injective (rx (m := m) (n := n)) := by
  intro A B h
  ext i j
  exact Rat.cast_injective (α := ℝ) (congrArg (fun M => M i j) h)

lemma DefinedOver.closure_rat [Fintype m] [Fintype n] {V : Submodule ℝ (Matrix m n ℝ)}
    (h : DefinedOver ℚ V) {A} (hA : A ∈ V) :
    A ∈ closure {B | B ∈ V ∧ ∃ q, B = rx q} := by
  unfold DefinedOver at h
  rw [← h] at hA
  induction hA using Submodule.span_induction with
  | mem A hA => exact subset_closure hA
  | zero => exact subset_closure ⟨V.zero_mem, 0, rx_zero.symm⟩
  | add _ _ _ _ ha hb =>
    apply map_mem_closure₂ continuous_add ha hb
    rintro _ ⟨hq, q, rfl⟩ _ ⟨hr, r, rfl⟩
    exact ⟨V.add_mem hq hr, q + r, (rx_add _ _).symm⟩
  | smul c _ _ ha =>
    apply map_mem_closure₂ continuous_smul (Rat.denseRange_cast c) ha
    rintro _ ⟨r, rfl⟩ _ ⟨hq, q, rfl⟩
    exact ⟨V.smul_mem _ hq, r • q, (rx_smul _ _).symm⟩

lemma coeff_rx_mul [Fintype n] (φ : Dual ℚ ℝ) (A : Matrix m n ℚ) (B : Matrix n p ℝ) :
    coeffMat φ (rx A * B) = rx A * coeffMat φ B :=
  coeffMat_mul_left _ _ _

lemma coeff_mul_rx [Fintype n] (φ : Dual ℚ ℝ) (A : Matrix m n ℝ) (B : Matrix n p ℚ) :
    coeffMat φ (A * rx B) = coeffMat φ A * rx B :=
  coeffMat_mul_right _ _ _

variable {g : ℕ}

lemma Loc.definedOver (D : Loc g) : DefinedOver ℚ D.L := D.rational

variable {A B : EndMat g}

lemma InfSp.zero : InfSp (0 : EndMat g) := by rw [InfSp, Matrix.mul_zero]; exact isSymm_zero

lemma InfSp.add (h : InfSp A) (h' : InfSp B) : InfSp (A + B) := by
  rw [InfSp, Matrix.mul_add]
  exact Matrix.IsSymm.add h h'

lemma InfSp.smul (h : InfSp A) (c : ℝ) : InfSp (c • A) := by
  rw [InfSp, Matrix.mul_smul]
  exact Matrix.IsSymm.smul h _

lemma InfSp.bracket (h : InfSp A) (h' : InfSp B) : InfSp (A * B - B * A) := by
  rw [infSp_iff] at *
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul,
    Matrix.mul_assoc, h, Matrix.mul_neg, ← Matrix.mul_assoc, h',
    Matrix.mul_assoc Aᵀ, h', Matrix.mul_neg, ← Matrix.mul_assoc Aᵀ, h]
  simp [Matrix.mul_assoc, Matrix.mul_sub]

lemma InfSp.coeffMat (h : InfSp A) (φ : Dual ℚ ℝ) : InfSp (coeffMat φ A) := by
  rw [InfSp, ← rx_J, ← coeff_rx_mul, rx_J]
  exact (Matrix.IsSymm.map h _).map _

/-- Centralizer of a rational matrix family in the symplectic Lie algebra. -/
def centralizer {ι : Type*} (f : ι → Matrix (Idx g) (Idx g) ℚ) : Loc g where
  L := {
    carrier := {x | InfSp x ∧ ∀ i, Commute x (rx (f i))}
    zero_mem' := ⟨.zero, fun _ => Commute.zero_left _⟩
    add_mem' hx hy := ⟨hx.1.add hy.1, fun i => (hx.2 i).add_left (hy.2 i)⟩
    smul_mem' c _ hx := ⟨hx.1.smul c, fun i => (hx.2 i).smul_left c⟩
  }
  bracket_closed _ _ hx hy := ⟨hx.1.bracket hy.1, fun i =>
    ((hx.2 i).mul_left (hy.2 i)).sub_left ((hy.2 i).mul_left (hx.2 i))⟩
  infSp _ hx := hx.1
  rational := definedOver (K := ℚ) (fun _ hx φ =>
    ⟨hx.1.coeffMat φ, fun i => by
      show _ * _ = _ * _
      rw [← coeff_mul_rx, ← coeff_rx_mul, (hx.2 i).eq]⟩)

def full (g : ℕ) : Loc g := centralizer (ι := Empty) Empty.elim

lemma loc_full (g : ℕ) : loc (full g) = {τ | IsSiegel τ} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, IsSiegel.infSp h, fun i => i.elim⟩⟩

theorem FullThetaUniform.assemblyStep [SliceThetaUniform] : FullThetaUniform := by
  constructor
  intro g
  rw [← loc_full]
  exact SliceThetaUniform.slice _ (by rw [loc_full]; exact IsSiegel.exists g)

/-! ## Rational commuting approximants -/

open MatrixAnalytic Filter Topology

lemma map_diag_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E × E → E} {c : E} (ha : AnalyticAt ℝ f (0, 0))
    (hl : ∀ x, f (x, 0) = c) (hr : ∀ y, f (0, y) = c + y) :
    (𝓝 0).map (fun x => f (x, x)) = 𝓝 c := by
  have hd := ha.hasStrictFDerivAt
  let L := fderiv ℝ f (0, 0)
  have hfd := hd.hasFDerivAt
  have he₁ : L.comp (ContinuousLinearMap.inl ℝ E E) = 0 := by
    apply (hfd.comp (f := ContinuousLinearMap.inl ℝ E E) 0 (ContinuousLinearMap.inl ℝ E E).hasFDerivAt).unique
    exact (hasFDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall hl)
  have he₂ : L.comp (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E := by
    apply (hfd.comp 0 (ContinuousLinearMap.inr ℝ E E).hasFDerivAt).unique
    exact ((hasFDerivAt_id 0).const_add c).congr_of_eventuallyEq (Eventually.of_forall hr)
  let δ := (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
  have hL : L.comp δ = ContinuousLinearMap.id ℝ E := by
    have hδ : δ = ContinuousLinearMap.inl ℝ E E + ContinuousLinearMap.inr ℝ E E := by
      ext; all_goals simp [δ]
    rw [hδ, ContinuousLinearMap.comp_add, he₁, he₂, zero_add]
  have hh : HasStrictFDerivAt (fun x => f (x, x)) (ContinuousLinearMap.id ℝ E) 0 := by
    rw [← hL]
    exact hd.comp (f := δ) 0 δ.hasStrictFDerivAt
  rw [hh.map_nhds_eq_of_surj LinearMap.range_id, hl]

lemma eventually_of_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E}
    {f : E × E → E} {c : E} (ha : AnalyticAt ℝ f (0, 0))
    (hl : ∀ x, f (x, 0) = c) (hr : ∀ y, f (0, y) = c + y)
    {P : E → Prop} (h : ∀ᶠ x in 𝓝 0, x ∈ V → f (x, x) ∈ V ∧ P (f (x, x))) :
    ∀ᶠ z in 𝓝 c, z ∈ V → P z := by
  obtain ⟨L, hL⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have hLv (x : V) : L x = x := LinearMap.congr_fun hL x
  have hLe (x) (hx : x ∈ V) : (L x : E) = x := congrArg Subtype.val (hLv ⟨x, hx⟩)
  let F := fun z : V × V => L (f (z.1, z.2))
  have hF : AnalyticAt ℝ F (0, 0) :=
    (L.toContinuousLinearMap.analyticAt _).comp <|
      ha.comp (f := V.subtypeL.prodMap V.subtypeL) ((V.subtypeL.prodMap V.subtypeL).analyticAt _)
  have hm : (𝓝 0).map (fun x => F (x, x)) = 𝓝 (L c) := by
    apply map_diag_nhds hF
    · intro; simp [F, hl]
    · intro; simp [F, hr, hLv]
  have he : ∀ᶠ z in 𝓝 (L c), P z.1 := by
    rw [← hm, eventually_map]
    have ht : Tendsto (Subtype.val (p := (· ∈ V))) (𝓝 (0 : V)) (𝓝 0) :=
      continuous_subtype_val.continuousAt
    filter_upwards [ht.eventually h] with x hx
    exact (hLe _ (hx x.2).1).symm ▸ (hx x.2).2
  filter_upwards [L.continuous_of_finiteDimensional.continuousAt.eventually he] with z hz hzV
  exact hLe _ hzV ▸ hz

variable {D : Loc g} {c y : EndMat g}

def tilt (c y : EndMat g) := (1/4 : ℝ) • (y * c - c * y)

def commuting (c y : EndMat g) := y - (c + c) * tilt c y

lemma tilt_anti (hc : Valid c) (y : EndMat g) :
    c * tilt c y = -(tilt c y * c) := by
  rw [tilt, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc y, ← Matrix.mul_assoc c c,
    hc.1, Matrix.mul_assoc c y]
  simp

lemma tilt_mem (hc : Valid c) (hD : c ∈ D.L) (hy : y ∈ D.L) : tilt c y ∈ D.anti c :=
  ⟨D.L.smul_mem _ (D.bracket_closed hy hD), tilt_anti hc _⟩

lemma commuting_mem (hc : Valid c) (hD : c ∈ D.L) (hy : y ∈ D.L) :
    commuting c y ∈ D.L := by
  have h := (Loc.mul_mem_anti hD (tilt_mem hc hD hy)).1
  rw [commuting, Matrix.add_mul]
  exact D.L.sub_mem hy (D.L.add_mem h h)

lemma commuting_eq (hc : Valid c) (y : EndMat g) :
    commuting c y = (1/2 : ℝ) • (y - c * y * c) := by
  rw [commuting, tilt, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_sub,
    ← Matrix.mul_assoc c c, hc.1, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc]
  module

lemma commuting_comm (hc : Valid c) (y : EndMat g) : Commute c (commuting c y) := by
  rw [commuting_eq hc]
  apply Commute.smul_right
  show _ * _ = _ * _
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (c * y),
    Matrix.mul_assoc c y, ← Matrix.mul_assoc c c, hc.1]
  simp [add_comm]

lemma eventually_commuting (hc : Valid c) (hD : c ∈ D.L) {U} (hU : U ∈ 𝓝 c) :
    ∀ᶠ z in 𝓝 c, z ∈ D.L → ∃ r ∈ U, Valid r ∧ r ∈ D.L ∧ Commute r z := by
  have hz : tilt c 0 = 0 := by simp [tilt]
  have ht : AnalyticAt ℝ (tilt c) 0 := by unfold tilt; fun_prop
  let R := fun x => cay c (tilt c x)
  have hr : AnalyticAt ℝ R 0 :=
    (analyticAt_cay (by simp [hz]) c).comp ht
  have hr0 : R 0 = c := by simp [R, hz]
  let f := fun z : EndMat g × EndMat g =>
    c + (R z.1 + c) * tilt c z.2 + commuting (R z.1) z.2
  have ha : AnalyticAt ℝ f (0, 0) := by
    have hrf : AnalyticAt ℝ (fun z : EndMat g × EndMat g => R z.1) (0, 0) :=
      hr.comp (f := Prod.fst) (x := (0, 0)) analyticAt_fst
    unfold f commuting tilt
    exact (analyticAt_const.fun_add ((hrf.fun_add analyticAt_const).matrix_mul
      (analyticAt_const.fun_smul ((analyticAt_snd.matrix_mul analyticAt_const).fun_sub
        (analyticAt_const.matrix_mul analyticAt_snd))))).fun_add
      (analyticAt_snd.fun_sub ((hrf.fun_add hrf).matrix_mul
        (analyticAt_const.fun_smul ((analyticAt_snd.matrix_mul hrf).fun_sub
          (hrf.matrix_mul analyticAt_snd)))))
  apply eventually_of_diag ha
  · intro; simp [f, commuting, tilt]
  · intro; simp [f, hr0, commuting]
  have hsmall : {x | SmallAt c x} ∈ 𝓝 (tilt c 0) :=
    hc.isOpen_small.mem_nhds (hz.symm ▸ hc.smallAt_zero)
  rw [← hr0] at hU
  filter_upwards [ht.continuousAt hsmall, hr.continuousAt hU] with x hs hxu hx
  obtain ⟨hv, hm, he⟩ := cay_spec hc hD (tilt_mem hc hD hx) hs
  have hf : f (x, x) = R x + commuting (R x) x := by
    have h3 := hv.add_mul_uncay hc
    rw [he] at h3
    simp [f, R, h3]
  rw [hf]
  exact ⟨D.L.add_mem hm (commuting_mem hv hm hx), R x, hxu, hv, hm,
    (Commute.refl _).add_right (commuting_comm hv x)⟩

lemma exists_commuting_rat {τ : Mat g} (h : τ ∈ loc D) {U} (hU : U ∈ 𝓝 τ) :
    ∃ z ∈ U, z ∈ loc D ∧ ∃ q, Commute (C z) (rx q) ∧ (J (Fin g) ℝ * rx q).PosDef := by
  have hu : ofC ⁻¹' U ∈ 𝓝 (C τ) :=
    h.1.valid.analyticAt_ofC.continuousAt (by rwa [h.1.ofC_C])
  have hc : ContinuousAt (fun x => J (Fin g) ℝ * x) (C τ) := by fun_prop
  have hev := (eventually_commuting h.1.valid h.2 hu).and
    (hc.eventually (eventually_posDef h.1.valid.2))
  obtain ⟨-, ⟨hx, hp⟩, hD, q, rfl⟩ :=
    mem_closure_iff_nhds.mp (D.definedOver.closure_rat h.2) _ hev
  obtain ⟨r, hr, hv, hm, hcomm⟩ := hx hD
  refine ⟨ofC r, hr, ⟨hv.ofC_siegel, by rwa [hv.C_ofC]⟩, q, ?_, hp (D.infSp hD)⟩
  rwa [hv.C_ofC]

end OAI.NumberTheory.Transcendence.Exponential.Siegel
