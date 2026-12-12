module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin.Comparison
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalTensorOperations
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.Analysis.Nash.GaloisOrbit
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs

/-!
# Coordinate patches and horizontal families

A smooth affine base admits open analytic coordinate patches. On each patch a
horizontal family gives a comparison germ. Tensor operations preserve horizontality.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin

open Filter _root_.Topology
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.IteratedPeriods FieldDifferentials
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber

variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] {t : ι → A}

section Patches
variable {K : Type} [CommRing K] [Algebra K ℂ] [Algebra K A]

lemma tends (x : A →ₐ[K] ℂ) :
    Tendsto (fun q : A →ₐ[K] ℂ => (q : A → ℂ)) (nearPt x) (𝓝 (x : A → ℂ)) :=
  tendsto_comap

/-- Shrinking a patch. -/
@[expose] public def CoordinatePatch.shrink (c : CoordinatePatch K t) (s : Set (ι → ℂ))
    (op : IsOpen s) (sub : s ⊆ c.s) : CoordinatePatch K t where
  s := s
  isOpen := op
  pt := c.pt
  hol r := (c.hol r).mono sub
  coord hz := c.coord (sub hz)
  openImage {z} hz := by
    have h : Tendsto (fun q : A →ₐ[K] ℂ => q ∘ t) (nearPt (c.pt z)) (𝓝 (c.pt z ∘ t)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp (tends _) _
    rw [c.coord (sub hz)] at h
    filter_upwards [h.eventually (op.eventually_mem hz), c.openImage (sub hz)]
      with _ m e using ⟨m, e.2⟩

variable (A K) in
abbrev CoordinateFiber := (Sp.map (algebraMap K A)).An (Sp.pt (algebraMap K ℂ))

def fromFiber (x : CoordinateFiber A K) : A →ₐ[K] ℂ :=
  { x.val.toRingHom with
    commutes' := by
      have h := x.property
      rw [Sp.map_pt] at h
      have e := congrArg Scheme.pt.toRingHom h
      simp only [Sp.toRingHom_pt] at e
      exact DFunLike.congr_fun e }

def toFiber (x : A →ₐ[K] ℂ) : CoordinateFiber A K :=
  ⟨Sp.pt x.toRingHom, by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact congrArg _ (RingHom.ext x.commutes)⟩

lemma fromFiber_toFiber (x : A →ₐ[K] ℂ) : fromFiber (toFiber x) = x :=
  let h := DFunLike.congr_fun (Sp.toRingHom_pt x.toRingHom)
  AlgHom.ext h

lemma tendsto_toFiber (x : CoordinateFiber A K) :
    Tendsto toFiber (nearPt (fromFiber x)) (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply (Sp.isEmbedding_toRingHom A).tendsto_nhds_iff.mpr
  change Tendsto (fun q => (fromFiber (toFiber q) : A → ℂ)) _ _
  simp_rw [fromFiber_toFiber]
  exact tends _

open Analytic in
lemma patches (fp : (algebraMap K A).FinitePresentation)
    (h : (algebraMap K A).FormalChart t) (x : A →ₐ[K] ℂ) :
    ∃ (c : CoordinatePatch K t) (z : c.s), c.p z = x := by
  obtain ⟨c, hx, e⟩ := (Sp.chart_map fp h (toFiber x).val.support).exists_anChart (x := toFiber x)
    (fun j => Sp.raw (t j)) (fun _ => Sp.regAt_raw _ _)
  simp only [Sp.eval_raw] at e
  have coord (y : CoordinateFiber A K) : c y = fromFiber y ∘ t := congrFun e y
  refine ⟨⟨c.target, c.open_target, fromFiber ∘ c.symm,
    fun r z hz => ?_, fun hz => (coord _).symm.trans (c.right_inv hz),
    fun hz => ?_⟩, ⟨_, c.map_source hx⟩,
    (congrArg _ (c.left_inv hx)).trans (fromFiber_toFiber x)⟩
  · exact ((Sp.regAt_toRingHom_apply (k := .hol) _ r).comp
      (regAt_subtype_val.comp (c.regOn_symm hz))).analyticAt
  · filter_upwards [(tendsto_toFiber _).eventually (c.open_source.eventually_mem (c.map_target hz))]
      with q hq
    have eq : c (toFiber q) = q ∘ t := by rw [coord, fromFiber_toFiber]
    rw [← eq]
    exact ⟨c.map_source hq, (congrArg _ (c.left_inv hq)).trans (fromFiber_toFiber q)⟩

/-- Patches cover. -/
public theorem covering [Algebra.Smooth K A] {a : ι → Axis A}
    (ax : AxisCoordinates K A t a) (x : A →ₐ[K] ℂ) :
    ∃ (c : CoordinatePatch K t) (z : c.s), c.p z = x ∧ ContractibleSpace c.s := by
  obtain ⟨b, hb⟩ := ax.basis
  obtain ⟨c, z, hx⟩ := patches (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    (.of_basis inferInstance b hb) x
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp c.isOpen z z.property
  have mem := Metric.mem_ball_self (x := z.val) hr
  exact ⟨c.shrink _ Metric.isOpen_ball sub, ⟨z, mem⟩, hx,
    (convex_ball z.val r).contractibleSpace ⟨_, mem⟩⟩

lemma slice (x : A →ₐ[K] ℂ) (a : Axis A) {σ} (hσ : a.const.comp σ = algebraMap K A)
    {P : (A →ₐ[K] ℂ) → Prop} (hP : ∀ᶠ q in nearPt x, P q) :
    ∀ᶠ w in 𝓝 (x a.t), ∃ q : A →ₐ[K] ℂ,
      P q ∧ q a.t = w ∧ q.toRingHom.comp a.const = x.toRingHom.comp a.const := by
  let := a.const.toAlgebra
  let := (x.toRingHom.comp a.const).toAlgebra
  obtain ⟨c, z, hz⟩ := patches (K := a.B) a.fp
    (a.ét.formallyEtale.formalChart_polynomial Polynomial.X (by simp))
    { x.toRingHom with commutes' := fun _ => rfl }
  have eq (r : A) : c.pt z r = x r := DFunLike.congr_fun hz r
  let f : ℂ → Unit → ℂ := fun w _ => w
  have hf : Tendsto f (𝓝 (x a.t)) (𝓝 z.val) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [← eq, show c.pt z a.t = z.val i from congrFun (c.coord z.property) i]
    exact tendsto_id
  have eqB w (r : a.B) : c.pt (f w) (a.const r) = x (a.const r) :=
    (c.pt (f w)).commutes r
  let q (w) : A →ₐ[K] ℂ :=
    { (c.pt (f w)).toRingHom with
      commutes' := by
        intro r
        change c.pt _ _ = _
        rw [← x.commutes r, ← hσ]
        exact eqB w _ }
  have hq : Tendsto q (𝓝 (x a.t)) (nearPt x) := by
    refine tendsto_comap_iff.mpr (tendsto_pi_nhds.mpr fun r => ?_)
    rw [← eq r]
    exact ((c.hol r z z.property).continuousAt.tendsto).comp hf
  filter_upwards [hq.eventually hP, hf.eventually (c.isOpen.eventually_mem z.property)]
    with w hw hmem
  exact ⟨q w, hw, congrFun (c.coord hmem) (), RingHom.ext (eqB w)⟩

open Function in
/-- Around a point of the patch, varying its i-th coordinate keeps us in the patch
with all base functions of the i-th axis constant. -/
public theorem CoordinatePatch.freeze [DecidableEq ι] (c : CoordinatePatch K t) {a : ι → Axis A}
    (ax : AxisCoordinates K A t a) {z} (hz : z ∈ c.s) (i : ι) :
    ∀ᶠ w in 𝓝 (z i),
      update z i w ∈ c.s ∧ c.pt (update z i w) (a i).t = w ∧
      (c.pt (update z i w)).toRingHom.comp (a i).const =
        (c.pt z).toRingHom.comp (a i).const := by
  obtain ⟨_, h⟩ := ax.factor i
  have sl := slice (c.pt z) (a i) h (c.openImage hz)
  have self : c.pt z (a i).t = z i :=
    (congrArg _ (ax.self i)).trans (congrFun (c.coord hz) i)
  rw [self] at sl
  filter_upwards [sl] with w hw
  obtain ⟨q, ⟨mem, eq⟩, wi, const⟩ := hw
  have e : q ∘ t = update z i w := by
    ext j
    by_cases hj : j = i
    · rw [hj, update_self, comp_apply, ← ax.self, wi]
    · rw [update_of_ne hj]
      refine Eq.trans ?_ (congrFun (c.coord hz) j)
      obtain ⟨r, er⟩ := ax.other i j hj
      rw [comp_apply, comp_apply, ← er]
      exact DFunLike.congr_fun const r
  rw [← e, eq]
  exact ⟨mem, wi, const⟩

end Patches

variable {K : Type} [Field K] [Algebra K ℂ] [Algebra K A]
  {n : Type} [DecidableEq n] [Fintype n]

section Bridge
variable {c : CoordinatePatch K t} {X : c.s → HodgeSystem n} {ω : Matrix n n Ω[A⁄K]}
  {C : (ι → ℂ) → Matrix n n ℂ}

open scoped Matrix.Norms.Elementwise

public theorem HorizontalFamily.horizontal (h : HorizontalFamily c.p X ω)
    (eq : ∀ z : c.s, C z = (X z).P.val) (z : c.s) :
    HasHorizontalGerm ω t (c.p z) C := by
  classical
  intro γ hγ
  let f (u) := γ.point u ∘ t
  let g (u) : c.s := if m : f u ∈ c.s then ⟨_, m⟩ else z
  have tend : Tendsto γ.point (𝓝 0) (nearPt (c.p z)) := by
    rw [← hγ]
    exact tendsto_comap_iff.mpr (tendsto_pi_nhds.mpr fun r => (γ.analytic r).continuousAt)
  have hg : ∀ᶠ u in 𝓝 (0 : ℂ),
      c.p (g u) = γ.point u ∧ f u = (g u).val ∧ C (f u) = (X (g u)).P.val := by
    filter_upwards [tend.eventually (c.openImage z.property)] with u hu
    rw [show g u = ⟨_, hu.1⟩ from dite_eq_left hu.1]
    exact ⟨hu.2, rfl, eq ⟨_, hu.1⟩⟩
  have cg : ContinuousAt g 0 := by
    apply tendsto_subtype_rng.mpr
    rw [← hg.self_of_nhds.2.1]
    exact (tendsto_pi_nhds.mpr fun i => (γ.analytic (t i)).continuousAt.tendsto).congr'
      (hg.mono fun _ e => e.2.1)
  rw [← hγ, hg.self_of_nhds.2.2]
  apply HasDerivAt.congr_of_eventuallyEq _ (hg.mono fun _ e => e.2.2)
  exact hasFDerivAtFilter_pi'.mpr fun i => hasFDerivAtFilter_pi'.mpr fun j =>
    h.fits γ g cg (hg.mono fun _ e => e.1) i j

public theorem HorizontalFamily.analytic (h : HorizontalFamily c.p X ω)
    (eq : ∀ z : c.s, C z = (X z).P.val) (z : c.s) :
    AnalyticAt ℂ C z := by
  apply Adelic.Surface.Supplement.Hartogs.analytic
  filter_upwards [c.isOpen.eventually_mem z.property] with y hy
  intro v
  let f := fun u : ℂ => y + u • v
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h0 : f 0 ∈ c.s := by simpa [f]
  let γ : AnalyticDisk K A := ⟨c.pt ∘ f, fun r => (c.hol r _ h0).comp hf⟩
  have d := h.horizontal eq ⟨_, h0⟩ γ rfl
  exact (d.congr_of_eventuallyEq ((hf.continuousAt.eventually (c.isOpen.eventually_mem h0)).mono
    fun _ hm => congrArg C (c.coord hm).symm)).differentiableAt

/-- On a patch (over an algebraic base field),
`FieldDifferentials.CellComparisonTheorem` applies. -/
public theorem HorizontalFamily.comparison (h : HorizontalFamily c.p X ω)
    (alg : ∀ k, algebraMap K ℂ k ∈ qbar)
    (eq : ∀ z : c.s, C z = (X z).P.val) (z : c.s) :
    ComparisonGerm CellComparison (X z) z C := by
  refine ⟨h.analytic eq z, eq z, ?_⟩
  have tend := OAI.Analysis.Nash.tendsto_galNear_pi (x := c.p z) (K := ⊤) (fun _ => trivial)
  filter_upwards [tend.eventually (eventually_comap.mp (c.openImage z.property))] with σ hs
  intro fix
  let q : A →ₐ[K] ℂ :=
    { σ.toRingHom.comp (c.p z).toRingHom with
      commutes' := fun r => by
        change σ (c.p z _) = _
        rw [AlgHom.commutes]
        exact fix ⟨_, alg r⟩ }
  obtain ⟨mem, eq'⟩ := hs q rfl
  refine ⟨_, h.conjugate σ z ⟨_, mem⟩ (congrArg AlgHom.toRingHom eq'.symm), ?_⟩
  rw [show σ ∘ z.val = q ∘ t from congrArg (σ ∘ ·) (c.coord z.property).symm]
  exact eq ⟨_, mem⟩

end Bridge

namespace HorizontalFamily

open Groups

variable {m : Type} [DecidableEq m] [Fintype m]
  {T : Type} [TopologicalSpace T]
  {x : T → A →ₐ[K] ℂ} {X : T → HodgeSystem n} {Y : T → HodgeSystem m}
  {ω : Matrix n n Ω[A⁄K]} {η : Matrix m m Ω[A⁄K]}

public theorem unit :
    HorizontalFamily x (fun _ => RSys.unit ..) 0 :=
  ⟨IsHorizontalOnDisks.const _, fun _ _ _ _ => .unit⟩

public theorem zero [IsEmpty n] :
    HorizontalFamily x X 0 := by
  refine ⟨fun _ _ _ _ i => isEmptyElim i, fun σ z w _ => ?_⟩
  rw [show (X w).P = 1 from Subsingleton.elim ..]
  exact .zero _

public theorem sum (h : HorizontalFamily x X ω) (k : HorizontalFamily x Y η) :
    HorizontalFamily x (fun z => (X z).sum (Y z)) (Matrix.fromBlocks ω 0 0 η) :=
  ⟨h.fits.sum k.fits, fun _ _ _ e =>
    .sum (h.conjugate _ _ _ e) (k.conjugate _ _ _ e)⟩

public theorem tens (h : HorizontalFamily x X ω) (k : HorizontalFamily x Y η) :
    HorizontalFamily x (fun z => (X z).tens (Y z)) (tensorConnection ω η) :=
  ⟨h.fits.tens k.fits, fun _ _ _ e =>
    .tensor (h.conjugate _ _ _ e) (k.conjugate _ _ _ e)⟩

public theorem dual (h : HorizontalFamily x X ω) :
    HorizontalFamily x (fun z => (X z).dual) (-ω.transpose) :=
  ⟨IsHorizontalOnDisks.dual _ h.fits, fun _ _ _ e => .dual (h.conjugate _ _ _ e)⟩

public theorem reindex (h : HorizontalFamily x X ω) (e : n ≃ m) :
    HorizontalFamily x (fun z => (X z).reindex e) (Matrix.reindex e e ω) := by
  refine ⟨fun γ t ht he i j => ?_, fun _ _ _ eq => .reindex e (h.conjugate _ _ _ eq)⟩
  change HasDerivAt _
    (- ((ω.map γ.contractDifferential).submatrix e.symm e.symm *
      (X (t 0)).P.val.submatrix e.symm e.symm) i j) _
  rw [Matrix.submatrix_mul_equiv]
  exact h.fits γ t ht he (e.symm i) (e.symm j)

open Matrix.GeneralLinearGroup in
public theorem reframe (h : HorizontalFamily x X ω)
    (b : GL n ℂ) (hb : IsRationalPoint ℚ b) (d : GL n A) :
    HorizontalFamily x (fun z => (X z).changeFrames b (map (x z).toRingHom d))
      (rightMulDifferentials (leftMulDifferentials d.val ω - d.val.map (KaehlerDifferential.D K A)) (d⁻¹).val) := by
  constructor
  · refine h.fits.epi (fun _ => Units.isUnit _) (fun _ => Units.isUnit _) b.val
      _ _ d.mul_inv (fun z => ?_)
    exact congrArg Units.val (inv_mul_cancel_right _ b)
  · intro σ z w e
    have eq : map (x w).toRingHom d = twist σ (map (x z).toRingHom d) := by
      rw [← e]
      rfl
    rw [eq]
    exact .reframe b _ b (h.conjugate _ _ _ e) hb hb

end HorizontalFamily

end OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin
