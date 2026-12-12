module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DifferentialSpan
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticDisk
public import Mathlib.Algebra.MvPolynomial.Eval


@[expose] public noncomputable section

open MvPolynomial KaehlerDifferential

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

variable {K : Type*} [Field K] [Algebra K ℂ]
  {A : Type*} [CommRing A] [Algebra K A]

def fieldDerivationTangent (hK : ∀ a, algebraMap K ℂ a ∈ qbar) (x : AffineComplexPoint K A) (δ : Derivation ℚ ℂ ℂ) : PointTangent x :=
  RingHom.Tangent.mk (fun a ↦ δ (x a)) (by simp) (by simp [δ.leibniz]) fun c => by
    rw [x.commutes]
    have e : D ℚ ℂ ((algebraMap K ℂ) c) = 0 :=
      Fields.D_eq_zero.mpr (mem_algebraicClosure_iff.mp (hK c))
    rw [← δ.liftKaehlerDifferential_comp_D, e, map_zero]

variable {ι R : Type*} [Fintype ι]

/-- Polynomial expression for a matrix of one-forms in given affine coordinates.
Suffices that they agree on all tangent vectors. -/
def ExpandsOnTangents (a : ι → A) (ω : Matrix R R Ω[A⁄K])
    (q : ι → Matrix R R (MvPolynomial ι qbar)) : Prop :=
  ∀ (x : AffineComplexPoint K A) (v : PointTangent x),
    ω.map (contractTangent x v) = ∑ b, v (a b) • (q b).map (aeval (x ∘ a))

/-- Polynomial expression for a matrix of one-forms in given affine coordinates. -/
def PolynomialExpansion (a : ι → A) (ω : Matrix R R Ω[A⁄K])
    (q : ι → Matrix R R (MvPolynomial ι K)) : Prop :=
  ∀ i j, ω i j = ∑ b, aeval a (q b i j) • D K A (a b)

variable {a : ι → A} {ω : Matrix R R Ω[A⁄K]}

omit [Algebra K ℂ] in
lemma exists_polynomialExpansion (gen : Function.Surjective (aeval (R := K) a)) (ω : Matrix R R Ω[A⁄K]) :
    ∃ q, PolynomialExpansion a ω q := by
  have sp : Submodule.span A (Set.range (D K A ∘ a)) = ⊤ := by
    apply top_unique
    rw [← span_range_derivation, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := gen x
    induction p using MvPolynomial.induction_on with
    | C => rw [aeval_C, Derivation.map_algebraMap]; exact Submodule.zero_mem _
    | add _ _ hf hg => rw [map_add, map_add]; exact Submodule.add_mem _ hf hg
    | mul_X _ i hf =>
      rw [map_mul, aeval_X, Derivation.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        (Submodule.smul_mem _ _ hf)
  choose c hc using fun i j => (Submodule.mem_span_range_iff_exists_fun A
    (v := D K A ∘ a) (x := ω i j)).mp (sp.symm ▸ Submodule.mem_top)
  choose q hq using fun i j b => gen (c i j b)
  refine ⟨fun b => Matrix.of fun i j => q i j b, fun i j => ?_⟩
  simp_rw [Matrix.of_apply, hq]
  exact (hc i j).symm

lemma PolynomialExpansion.contractTangent_eq {q : ι → Matrix R R (MvPolynomial ι K)}
    (hq : PolynomialExpansion a ω q) (x : AffineComplexPoint K A) (v : PointTangent x) :
    ω.map (contractTangent x v) = ∑ b, v (a b) • (q b).map (aeval (x ∘ a)) := by
  ext i j
  rw [Matrix.map_apply, hq, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.map_smulₛₗ, contractTangent_D, Matrix.smul_apply, Matrix.map_apply,
    Function.comp_def, ← comp_aeval a x]
  exact mul_comm _ _

def mapPolyToAlgebraics (hK : ∀ a, algebraMap K ℂ a ∈ qbar) :
    MvPolynomial ι K →+* MvPolynomial ι qbar :=
  MvPolynomial.map ((algebraMap K ℂ).codRestrict qbar hK)

omit [Fintype ι] in
lemma aeval_mapPolyToAlgebraics (hK : ∀ a, algebraMap K ℂ a ∈ qbar)
    (x : ι → ℂ) (p : MvPolynomial ι K) :
    aeval x (mapPolyToAlgebraics hK p) = aeval x p :=
  eval₂_map ((algebraMap K ℂ).codRestrict qbar hK) x (algebraMap qbar ℂ) p

lemma PolynomialExpansion.expandsOnTangents {q : ι → Matrix R R (MvPolynomial ι K)}
    (hq : PolynomialExpansion a ω q) (hK : ∀ a, algebraMap K ℂ a ∈ qbar) :
    ExpandsOnTangents a ω (fun b => (q b).map (mapPolyToAlgebraics hK)) := by
  intro x v
  rw [hq.contractTangent_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ext i j
  simp only [Matrix.map_apply, aeval_mapPolyToAlgebraics]

lemma exists_expandsOnTangents (hK : ∀ a, algebraMap K ℂ a ∈ qbar)
    (gen : Function.Surjective (aeval (R := K) a)) (ω : Matrix R R Ω[A⁄K]) :
    ∃ q, ExpandsOnTangents a ω q := by
  obtain ⟨_,hq⟩ := exists_polynomialExpansion gen ω
  exact ⟨_,hq.expandsOnTangents hK⟩

lemma Chart.discrepancyMap_eq_contract (hK : ∀ a, algebraMap K ℂ a ∈ qbar)
    {C : Chart} [DecidableEq C.R]
    {a : C.B → A} {ω : Matrix C.R C.R Ω[A⁄K]}
    (hq : ExpandsOnTangents a ω C.conn) (x : AffineComplexPoint K A) (δ : Derivation ℚ ℂ ℂ) :
    C.discrepancyMap (x ∘ a) δ.liftKaehlerDifferential =
      (C.comparison (x ∘ a))⁻¹ * ((C.comparison (x ∘ a)).map δ +
        ω.map (contractTangent x (fieldDerivationTangent hK x δ)) * (C.comparison (x ∘ a))) := by
  rw [Chart.discrepancyMap_eq, hq _ _, Matrix.sum_mul]
  simp_rw [Derivation.liftKaehlerDifferential_comp_D, Matrix.smul_mul]
  have hInv :
      @Matrix.inv C.R ℂ C.finR (fun i j => Classical.propDecidable (i = j)) _ =
        @Matrix.inv C.R ℂ C.finR ‹DecidableEq C.R› _ :=
    congrArg (fun d : DecidableEq C.R => @Matrix.inv C.R ℂ C.finR d _)
      (Subsingleton.elim _ _)
  rw [hInv]
  rfl

open Filter Topology

variable [Fintype R]

/-- Analytic disk test for horizontality, in the given affine coordinates:
for any holomorphic disk `γ` through points of `s`, the matrix `c` has derivative
given by evaluating `ω` against the velocity. We assume the disk only as a germ,
requiring the coordinates to be holomorphic there.

-/
def DiskHorizontal (a : ι → A) (s : Set (ι → ℂ)) (ω : Matrix R R Ω[A⁄K])
    (c : (ι → ℂ) → Matrix R R ℂ) : Prop :=
  ∀ (γ : ℂ → AffineComplexPoint K A),
    (∀ b, AnalyticAt ℂ (fun z => γ z (a b)) 0) →
    (∀ᶠ z in 𝓝 (0 : ℂ), γ z ∘ a ∈ s) →
    ∀ v : PointTangent (γ 0), (∀ u, HasDerivAt (fun z => γ z u) (v u) 0) →
    ∀ i j, HasDerivAt (fun z => c (γ z ∘ a) i j)
      (- ((ω.map (contractTangent (γ 0) v)) * c (γ 0 ∘ a)) i j) 0

omit [Fintype ι] in
lemma exists_tangent_of_analytic_coordinates (gen : Function.Surjective (aeval (R := K) a)) (γ : ℂ → AffineComplexPoint K A)
    (h : ∀ b, AnalyticAt ℂ (fun z => γ z (a b)) 0) :
    ∃ v : PointTangent (γ 0), ∀ u, HasDerivAt (fun z => γ z u) (v u) 0 := by
  have hd (u) : DifferentiableAt ℂ (fun z => γ z u) 0 := by
    obtain ⟨p, rfl⟩ := gen u
    induction p using MvPolynomial.induction_on with
    | C => simp only [aeval_C, AlgHom.commutes]; exact differentiableAt_const _
    | add _ _ hf hg => simp only [map_add]; exact hf.fun_add hg
    | mul_X _ _ hf => simp only [map_mul, aeval_X]; exact hf.fun_mul (h _).differentiableAt
  refine ⟨.mk (fun u => deriv (fun z => γ z u) 0) ?_ ?_ ?_, fun u => (hd u).hasDerivAt⟩
  · intro u u'
    simp only [map_add]
    exact ((hd u).hasDerivAt.add (hd u').hasDerivAt).deriv
  · intro u u'
    simp only [map_mul]
    rw [((hd u).hasDerivAt.fun_mul (hd u').hasDerivAt).deriv, add_comm, mul_comm _ (γ 0 u')]
    rfl
  · intro c
    simp only [AlgHom.commutes, deriv_const']

def horizontalDifferential (q : ι → Matrix R R (MvPolynomial ι qbar))
    (c : (ι → ℂ) → Matrix R R ℂ) (x : ι → ℂ) (i j : R) :
    (ι → ℂ) →L[ℂ] ℂ :=
  -∑ b, (((q b).map (aeval x)) * c x) i j • ContinuousLinearMap.proj b

theorem horizontalDifferential_apply (q : ι → Matrix R R (MvPolynomial ι qbar))
    (c : (ι → ℂ) → Matrix R R ℂ) (x v : ι → ℂ) (i j : R) :
    horizontalDifferential q c x i j v = - ∑ b, (((q b).map (aeval x)) * c x) i j * v b := by
  simp [horizontalDifferential]

variable {c : (ι → ℂ) → Matrix R R ℂ} {s : Set (ι → ℂ)}
    {q : ι → Matrix R R (MvPolynomial ι qbar)}

theorem horizontalDifferential_comp_velocity (hq : ExpandsOnTangents a ω q) (x : AffineComplexPoint K A) (v : PointTangent x) (i j : R) :
    - ((ω.map (contractTangent x v)) * c (x ∘ a)) i j =
      horizontalDifferential q c (x ∘ a) i j (v ∘ a) := by
  rw [horizontalDifferential_apply, hq _ _, Matrix.sum_mul, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_apply]
  exact mul_comm _ _

theorem diskHorizontal_of_within (hq : ExpandsOnTangents a ω q)
    (h : ∀ x ∈ s, ∀ i j, HasFDerivWithinAt (fun z => c z i j) (horizontalDifferential q c x i j) s x) :
    DiskHorizontal a s ω c := by
  intro γ ha hs v hv i j
  have hd := ((differentiableAt_pi (Φ := fun z => γ z ∘ a)).mpr
    (fun i => (ha i).differentiableAt)).hasDerivAt
  have eq : deriv (fun z => γ z ∘ a) 0 = v ∘ a := by
    ext b
    exact ((hasFDerivAt_apply b _).comp_hasDerivAt _ hd).unique (hv _)
  rw [horizontalDifferential_comp_velocity hq, ← eq]
  exact (h _ hs.self_of_nhds i j).comp_hasDerivAt 0 hd hs

theorem DiskHorizontal.hasDerivAt_of_disk (h : DiskHorizontal a s ω c)
    (hq : ExpandsOnTangents a ω q) (gen : Function.Surjective (aeval (R := K) a))
    (realize : ∀ x ∈ s, ∃ y : AffineComplexPoint K A, y ∘ a = x)
    {γ : ℂ → ι → ℂ} (ha : AnalyticAt ℂ γ 0)
    (hs : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ s)
    {v} (hv : HasDerivAt γ v 0) (i j) :
    HasDerivAt (fun z => c (γ z) i j) (horizontalDifferential q c (γ 0) i j v) 0 := by
  have : Nonempty (AffineComplexPoint K A) := ⟨(realize _ hs.self_of_nhds).choose⟩
  choose! point hpt using realize
  let y := point ∘ γ
  have e : ∀ᶠ z in 𝓝 (0 : ℂ), γ z = y z ∘ a := hs.mono fun _ hz => (hpt _ hz).symm
  have hay (b) : AnalyticAt ℂ (fun z => y z (a b)) 0 :=
    (((ContinuousLinearMap.proj b : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha).congr <|
      e.mono fun _ hz => congrFun hz b
  obtain ⟨w, hw⟩ := exists_tangent_of_analytic_coordinates gen y hay
  have hc := h y hay (by filter_upwards [e, hs] with z he hz; rwa [← he]) w hw i j
  rw [horizontalDifferential_comp_velocity hq, ← e.self_of_nhds] at hc
  have ev : v = w ∘ a := by
    funext b
    have hh : HasDerivAt (fun z => γ z b) (w (a b)) 0 :=
      (hw (a b)).congr_of_eventuallyEq (e.mono fun _ hz => congrFun hz b)
    exact (((ContinuousLinearMap.proj b : (ι → ℂ) →L[ℂ] ℂ).hasFDerivAt).comp_hasDerivAt
      _ hv).unique hh
  rw [ev]
  exact hc.congr_of_eventuallyEq (e.mono fun _ hz => congrArg (fun x => c x i j) hz)

theorem DiskHorizontal.hasFDerivWithinAt (h : DiskHorizontal a s ω c)
    (hq : ExpandsOnTangents a ω q) (gen : Function.Surjective (aeval (R := K) a))
    (realize : ∀ x ∈ s, ∃ y : AffineComplexPoint K A, y ∘ a = x) {x} (hx : x ∈ s)
    (smooth : ∃ r, AnalyticAt ℂ r x ∧ (∀ᶠ z in 𝓝 x, r z ∈ s) ∧ r =ᶠ[𝓝[s] x] id)
    {i j} (hd : DifferentiableWithinAt ℂ (fun z => c z i j) s x) :
    HasFDerivWithinAt (fun z => c z i j) (horizontalDifferential q c x i j) s x := by
  obtain ⟨L, hL⟩ := hd
  let R := horizontalDifferential q c x i j
  obtain ⟨r, ra, rs, re⟩ := smooth
  have rx : r x = x := re.eq_of_nhdsWithin hx
  have dr := ra.differentiableAt.hasFDerivAt
  have eq : (L - R).comp (fderiv ℂ r x) = 0 := by
    refine ContinuousLinearMap.ext fun v => sub_eq_zero.mpr ?_
    let p (z : ℂ) := x + z • v
    have pa : AnalyticAt ℂ p 0 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have pd : HasDerivAt p v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x
    have px : p 0 = x := by simp [p]
    have zx : x = (r ∘ p) 0 := by rw [Function.comp_apply, px, rx]
    have point : Tendsto p (𝓝 0) (𝓝 x) := by rw [← px]; exact pa.continuousAt
    have zs := point.eventually rs
    have zd := dr.comp_hasDerivAt_of_eq 0 pd px.symm
    have dd := h.hasDerivAt_of_disk hq gen realize (ra.comp_of_eq pa px) zs zd i j
    rw [← zx] at dd
    exact (hL.comp_hasDerivAt_of_eq _ zd zs zx).unique dd
  have h0 : HasFDerivWithinAt (𝕜 := ℂ) ⇑(L - R) 0 s x := by
    refine (((L - R).hasFDerivAt.comp x dr).hasFDerivWithinAt.congr_fderiv eq).congr_of_eventuallyEq
      ?_ (congrArg ⇑(L - R) rx.symm)
    exact re.symm.mono fun _ hy => congrArg ⇑(L - R) hy
  simpa using (hL.sub (L - R).hasFDerivAt.hasFDerivWithinAt).add h0

end OAI.NumberTheory.Transcendence.IteratedPeriods
