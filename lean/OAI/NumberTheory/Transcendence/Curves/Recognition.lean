module

public import OAI.NumberTheory.Transcendence.Curves.PeriodSpec
public import OAI.NumberTheory.Transcendence.Curves.Scheme.ComponentSpec
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import OAI.NumberTheory.Transcendence.Curves.Connectivity
import OAI.NumberTheory.Transcendence.Curves.Scheme.HdR
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
import OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient.Dictionary
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open AlgebraicGeometry MeasureTheory KaehlerDifferential
open scoped ContDiff

namespace OAI.NumberTheory.Transcendence.Curves.Recognition

section
variable (k A : Type) [Field k] [CommRing A] [Algebra k A]

theorem smooth_relative :
    SmoothCurve k A ↔
      SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
  smoothCurve_iff_sp.trans Scheme.Hom.smoothOfRelativeDimension_iff_rdim.symm

theorem smooth_connected :
    SmoothCurve k A ∧ ConnectedSpace (PrimeSpectrum A) ↔
      Algebra.Smooth k A ∧ IsDomain A ∧ ringKrullDim A = 1 := by
  let f := Sp.map (algebraMap k A)
  have sm : Smooth f ↔ Algebra.Smooth k A :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).trans RingHom.smooth_algebraMap
  have dim [Smooth f] [ConnectedSpace (Sp A)] (x : Sp A) :
      f.rdim x = 1 ↔ ringKrullDim A = 1 := by
    have h := (f.rdim_eq_dim x).trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A)
    rw [← h]
    norm_cast
  rw [smoothCurve_iff_sp]
  constructor
  · rintro ⟨⟨(s : Smooth f), d⟩, (c : ConnectedSpace (Sp A))⟩
    let ⟨x⟩ := c.toNonempty
    exact ⟨sm.mp s, (affine_isIntegral_iff _).mp f.isIntegral_of_smooth, (dim x).mp (d x)⟩
  · rintro ⟨sm', _, d⟩
    have := sm.mpr sm'
    have c : ConnectedSpace (PrimeSpectrum A) := inferInstance
    have c' : ConnectedSpace (Sp A) := c
    exact ⟨⟨this, fun x => (dim x).mpr d⟩, c⟩

/-- ∧ⁿ Ω = 0 for n ≥ 2, so all regular differentials are closed. -/
theorem exterior [SmoothCurve k A] {n : ℕ} (hn : 1 < n) :
    Subsingleton (⋀[A]^n Ω[A⁄k]) := by
  have := SmoothCurve.smooth_aff k A
  have := Geo.NΓ_subsingleton_high (SFT.aff k A) (i := n) (fun x => by
    rw [SmoothCurve.rdim_aff]; exact_mod_cast hn)
  let i := GA.Exterior.power A (LogFam.rd (algebraMap k A)).Omega n
  have := ((HdR.sectionMap_bij k A n).injective.comp i.injective).subsingleton
  exact (exteriorPower.map_surjective (f := (HdR.readOmega k A).symm.toLinearMap)
    (HdR.readOmega k A).symm.surjective).subsingleton

end

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {ι : k →+* ℂ}

theorem poles (L : Line k) (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
    (σ : K →+* ℂ) :
    (L.poles (σ.comp (algebraMap k K)) : Set ℂ) = σ '' L.d.rootSet K := by
  let := (σ.comp (algebraMap k K)).toAlgebra
  have h := (IsAlgClosed.splits (L.d.map (algebraMap k K))).image_rootSet
    (show K →ₐ[k] ℂ from { σ with commutes' := fun _ => rfl })
  change σ '' _ = _ at h
  rw [h]
  ext z
  rw [Finset.mem_coe, Line.mem_poles, Polynomial.mem_rootSet, and_iff_right L.ne]
  rfl

theorem curve_of_cover {L : Line k} (B : Cover L) : SmoothCurve k B :=
  inferInstance

private theorem coord : CurveCoord := CurveCoord.assemblyStep

/-- Coordinate chart with regular parameter and analytic inverse. -/
theorem chart [SmoothCurve k A] (x : Sol ι A) :
    ∃ (e : OpenPartialHomeomorph (Sol ι A) ℂ) (t : A),
      x ∈ e.source ∧
      (∀ y ∈ e.source, e y = y t) ∧
      (∀ z ∈ e.target, ∀ b : A, AnalyticAt ℂ (fun u => e.symm u b) z) := by
  obtain ⟨e,hx,t,he⟩ := coord.coordinate x
  exact ⟨_, t, hx, he, fun z hz b =>
    ((Sol.regAt_iff.mp (e.symm_regAt hz)).self_of_nhds b).analyticAt⟩

open Set

variable {c : ℝ → Sol ι A}

/-- Pullback coefficient at a differentiable parameter: depends only on
the differential itself, not the expression. -/
theorem pullCoeff_independent (t : ℝ)
    (d : ∀ a, DifferentiableAt ℝ (fun s => c s a) t)
    {e f : List (A × A)} (h : omegaExpr k e = omegaExpr k f) :
    pullCoeff c e t = pullCoeff c f t := by
  let := ι.toAlgebra
  let := (c t).toRingHom.toAlgebra
  have : IsScalarTower k A ℂ := .of_algebraMap_eq fun a => ((c t).commutes a).symm
  let D : Derivation k A ℂ :=
    { toFun a := deriv (fun s => c s a) t
      map_add' a b := by
        simp only [map_add]
        exact deriv_fun_add (d a) (d b)
      map_smul' r a := by
        simp only [Sol.map_smul]
        exact deriv_const_mul (ι r) (d a)
      map_one_eq_zero' := by
        change deriv (fun s => c s 1) t = 0
        simp
      leibniz' a b := by
        change deriv (fun s => c s (a*b)) t = _
        simp only [map_mul]
        rw [deriv_fun_mul (d a) (d b), mul_comm _ (c t b), add_comm]
        rfl }
  have eq (l) : pullCoeff c l t = D.liftKaehlerDifferential (omegaExpr k l) := by
    simp only [pullCoeff, omegaExpr, map_list_sum, List.map_map, Function.comp_def,
      map_smul, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  rw [eq, eq, h]

/-! ### The simplex version of iterated integrals -/

variable {n : ℕ}

/-- Open simplex in reverse chronological indexing. -/
def simplex (n : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictAnti t ∧ ∀ i, t i ∈ Ioo 0 x}

private lemma measurable_simplex (n : ℕ) (x : ℝ) :
    MeasurableSet (simplex n x) := by
  rw [simplex, Set.ofPred_and]
  refine .inter ?_ ?_
  · unfold StrictAnti
    simp only [Set.ofPred_forall]
    exact .iInter fun i => .iInter fun j => .iInter fun _ =>
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  · rw [Set.ofPred_forall]
    exact .iInter fun _ => (measurable_pi_apply _) measurableSet_Ioo

private lemma cons {s : ℝ} {t : Fin n → ℝ} {x : ℝ} :
    Fin.cons s t ∈ simplex (n+1) x ↔ s ∈ Ioo 0 x ∧ t ∈ simplex n s := by
  simp only [simplex, Set.mem_ofPred_eq, StrictAnti, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.succ_lt_succ_iff, mem_Ioo]
  simp
  exact ⟨fun ⟨⟨h,e⟩,a,b⟩ => ⟨a,e,fun i => ⟨(b i).1,h i⟩⟩,
    fun ⟨a,e,b⟩ => ⟨⟨fun i => (b i).2,e⟩,a,fun i => ⟨(b i).1,(b i).2.trans a.2⟩⟩⟩

variable {α : Type}
variable {w : α → ℝ → ℂ}

/-- Integrability and simplex formula for arbitrary L¹ integrands. -/
theorem integrable_simplex (hw : ∀ i, IntervalIntegrable (w i) volume 0 1)
    (l : Fin n → α) {x : ℝ} (hx : x ≤ 1) :
    IntegrableOn (fun t => ∏ i, w (l i) (t i)) (simplex n x) := by
  suffices IntegrableOn (fun t => ∏ i, w (l i) (t i))
      (univ.pi fun _ => Ioc 0 1) from
    this.mono_set (fun _ h i _ => ⟨(h.2 i).1, (h.2 i).2.le.trans hx⟩)
  rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  exact .fintype_prod fun i => (hw (l i)).1

theorem simplex_formula (hw : ∀ i, IntervalIntegrable (w i) volume 0 1)
    (l : Fin n → α) {x : ℝ} (hx : x ∈ Icc 0 1) :
    wordIntegral w (List.ofFn l) x = ∫ t in simplex n x, ∏ i, w (l i) (t i) := by
  induction n generalizing x with
  | zero =>
    have : simplex 0 x = univ := by simp [simplex, StrictAnti]
    simp [wordIntegral, this, Measure.real, volume_pi]
  | succ n ih =>
    symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have he : MeasurePreserving e :=
      .symm _ (volume_preserving_piFinSuccAbove _ _)
    rw [← integral_indicator (measurable_simplex _ _),
      ← he.integral_comp e.measurableEmbedding, Measure.volume_eq_prod, integral_prod]
    · rw [List.ofFn_succ, wordIntegral, intervalIntegral.integral_of_le hx.1,
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1
      funext s
      have ec (t : Fin n → ℝ) : e (s,t) = Fin.cons s t := by
        simp [e]
        rfl
      simp_rw [ec]
      by_cases hs : s ∈ Ioo 0 x
      · rw [indicator_of_mem hs,
          ih _ ⟨hs.1.le,hs.2.le.trans hx.2⟩, ← integral_indicator (measurable_simplex _ _),
          ← integral_const_mul]
        congr 1
        funext t
        by_cases ht : t ∈ simplex n s
        · rw [indicator_of_mem (cons.mpr ⟨hs,ht⟩), indicator_of_mem ht, Fin.prod_univ_succ]
          simp
        · rw [indicator_of_notMem (mt cons.mp fun h => ht h.2), indicator_of_notMem ht, mul_zero]
      · classical
        simp [Set.indicator, cons, hs]
    · have h := (integrable_indicator_iff (measurable_simplex _ _)).mpr
        (integrable_simplex hw l hx.2)
      exact (he.integrable_comp h.1).mpr h

/-- Simplex formula on our curves. -/
theorem iterated (hc : PiecewiseSmooth c) (l : Fin n → List (A × A)) :
    IntegrableOn (fun t => ∏ i, pullCoeff c (l i) (t i)) (simplex n 1) ∧
    wordIntegral (pullCoeff c) (List.ofFn l) 1 =
      ∫ t in simplex n 1, ∏ i, pullCoeff c (l i) (t i) :=
  have hi := CurvePeriods.Coefficient.pullCoeff_integrable hc
  ⟨integrable_simplex hi l le_rfl, simplex_formula hi l ⟨zero_le_one,le_rfl⟩⟩

/-- Differential characterization at finite truncation, coefficientwise.
Empty coefficient normalized throughout. -/
structure Solves (n : ℕ) (t : ℕ → ℝ) (w : α → ℝ → ℂ)
    (U : List α → ℝ → ℂ) (j : ℕ) : Prop where
  continuous (l : List α) (hj : l.length ≤ j) : ContinuousOn (U l) (Icc 0 1)
  nil : EqOn (U []) (fun _ => 1) (Icc 0 1)
  init (a : α) (l : List α) (hj : l.length < j) : U (a :: l) 0 = 0
  cons (a : α) (l : List α) (hj : l.length < j)
      (i) (hi : i < n) (s) (hs : s ∈ Ioo (t i) (t (i+1))) :
    HasDerivAt (U (a :: l)) (w a s * U l s) s

variable {t : ℕ → ℝ}

private lemma unique_pieces (z : t 0 = 0) (o : t n = 1)
    (m : ∀ i, i < n → t i < t (i+1)) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (z' : f 0 = 0)
    (d : ∀ i, i < n → ∀ x ∈ Ioo (t i) (t (i+1)), x ∈ Icc (0:ℝ) 1 → HasDerivAt f 0 x)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    f x = 0 := by
  suffices h : ∀ i (hi : i ≤ n) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
      (hle : x ≤ t i), f x = 0 from h n le_rfl x hx (o ▸ hx.2)
  have ht : MonotoneOn t (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic (fun i _ _ hi => (m i hi).le)
  intro i hi
  induction i with
  | zero =>
    intro x hx hle
    rw [z] at hle
    rwa [le_antisymm hle hx.1]
  | succ i ih =>
    intro x hx hle
    have h : i ≤ n := Nat.le_of_succ_le hi
    have h0 : 0 ≤ t i := z ▸ ht (Nat.zero_le _) h (Nat.zero_le _)
    rcases le_total x (t i) with hle' | hle'
    · exact ih h x hx hle'
    have sub := Icc_subset_Icc h0 hx.2
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle'
      (hf.mono sub) (f' := fun _ => 0)
      (fun y hy => d i hi y ⟨hy.1,hy.2.trans_le hle⟩ (sub ⟨hy.1.le,hy.2.le⟩))
      intervalIntegrable_const
    simpa [ih h _ (sub ⟨le_rfl,hle'⟩) le_rfl] using eq.symm

theorem Solves.unique (z : t 0 = 0) (o : t n = 1)
    (m : ∀ i, i < n → t i < t (i+1))
    {U V : List α → ℝ → ℂ} {j : ℕ} (u : Solves n t w U j) (v : Solves n t w V j)
    (l : List α) (hj : l.length ≤ j) :
    EqOn (U l) (V l) (Icc 0 1) := by
  induction l with
  | nil => exact u.nil.trans v.nil.symm
  | cons a l ih =>
    intro x hx
    refine sub_eq_zero.mp (unique_pieces z o m
      ((u.continuous _ hj).sub (v.continuous _ hj)) ?_ ?_ x hx)
    · simp [u.init a l hj, v.init a l hj]
    · intro i hi s hs hs'
      have d := (u.cons a l hj i hi s hs).sub (v.cons a l hj i hi s hs)
      simpa [ih (Nat.le_of_succ_le hj) hs'] using d

theorem solves_integral (z : t 0 = 0) (o : t n = 1)
    (cont : ContinuousOn c (Icc 0 1))
    (piece : ∀ i, i < n → t i < t (i+1) ∧
      ∀ a : A, ContDiffOn ℝ 1 (fun s => c s a) (Icc (t i) (t (i+1))))
    (e : α → List (A × A)) (j : ℕ) :
    Solves n t (fun a => pullCoeff c (e a))
      (fun l => wordIntegral (pullCoeff c) (l.map e)) j := by
  have hc : PiecewiseSmooth c := ⟨cont, n, t, z, o, piece⟩
  have ht : MonotoneOn t (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic (fun i _ _ hi => (piece i hi).1.le)
  constructor
  · intro l _
    exact (CurvePeriods.Coefficient.continuousOn_word hc _).mono Icc_subset_uIcc
  · intro; simp [wordIntegral]
  · simp [wordIntegral]
  · intro a l _ i hi s hs
    have h0 : 0 ≤ t i := z ▸ ht (Nat.zero_le _) hi.le (Nat.zero_le _)
    have h1 : t (i+1) ≤ 1 := o ▸ ht hi self_mem_Iic hi
    have hsub : Ioo (t i) (t (i+1)) ⊆ uIcc 0 1 :=
      Ioo_subset_Icc_self.trans ((Icc_subset_Icc h0 h1).trans Icc_subset_uIcc)
    have hcoeff (b : List (A × A)) :
        ContinuousOn (pullCoeff c b) (Ioo (t i) (t (i+1))) := by
      have d (f : A) := ((piece i hi).2 f).mono Ioo_subset_Icc_self
      induction b with
      | nil => exact continuousOn_const
      | cons p b ih =>
        exact ((d p.1).continuousOn.mul
          ((d p.2).deriv_of_isOpen (m := 0) isOpen_Ioo (by simp)).continuousOn).add ih
    have cf := (hcoeff (e a)).mul
      ((CurvePeriods.Coefficient.continuousOn_word hc (l.map e)).mono hsub)
    simp only [List.map_cons, wordIntegral]
    exact intervalIntegral.integral_hasDerivAt_right
      (CurvePeriods.Coefficient.intervalIntegrable_word hc _ _ (hsub hs))
      (cf.stronglyMeasurableAtFilter isOpen_Ioo _ hs) (isOpen_Ioo.continuousOn_iff.mp cf hs)

/-- Every class on a smooth affine curve is represented by a smooth
path, even after constant extension through the endpoints. -/
theorem smooth [SmoothCurve k A] {x y : Sol ι A} (γ : πpath x y) :
    ∃ p : Path x y, Path.Homotopic.Quotient.mk p = γ ∧
      (∀ a : A, ContDiff ℝ ∞ (fun t => p.extend t a)) ∧ PiecewiseSmooth p.extend := by
  let := coord
  obtain ⟨p,rfl,h,hp⟩ := IteratedComparison.assemblyStep.smooth γ
  exact ⟨p,rfl,fun _ => contDiff_iff_contDiffAt.mpr fun t =>
    ((Sol.regAt_apply _ _).comp (h t)).contDiffAt, hp⟩

/-- Flexibility of the generator set. -/
def Strict : Prop :=
  ∀ z : ℂ, z ∈ periods ↔
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra qbar A) (_ : SmoothCurve qbar A),
      GeoConn qbar A ∧
      ∃ c : ℝ → Sol (algebraMap qbar ℂ) A, PiecewiseSmooth c ∧
        (∀ a : A, ContDiff ℝ ∞ (fun t => c t a)) ∧
        (∀ a, c 0 a ∈ qbar) ∧ (∀ a, c 1 a ∈ qbar) ∧
        ∃ l, z = wordIntegral (pullCoeff c) l 1

end OAI.NumberTheory.Transcendence.Curves.Recognition
