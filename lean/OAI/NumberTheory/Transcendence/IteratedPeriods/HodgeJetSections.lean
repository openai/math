module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FiltrationArcDetection
public import OAI.NumberTheory.Transcendence.IteratedPeriods.JetSectionData
public import OAI.NumberTheory.Transcendence.IteratedPeriods.LocalHodgeFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MovingFrameTransversality

/-!
# Lifting jets to filtered Hodge sections

A section with Nash de Rham coordinates lifts through the high-filtration
rows. The Gauss–Manin connection then transfers the jet along a transverse arc
to a finite filtration program.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis OAI.Analysis.Nash Schanuel.Flags Schanuel.Osculation Schanuel.Specialization
open Filter Matrix PowerSeries MatrixAnalytic
open scoped Topology Matrix.Norms.Elementwise

variable {ι n e : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  [Fintype e] [DecidableEq e] {x : ι → ℂ} {k : IntermediateField ℚ ℂ}

local notation "A" => PowerSeries k
local notation "B" => PowerSeries ℂ

omit [DecidableEq ι] in
private lemma nashAt_vecMul {U V : Type} [Fintype U] [Fintype V]
    {v : (ι → ℂ) → U → ℂ} {M : (ι → ℂ) → Matrix U V ℂ}
    (h : NashAt x v) (a : NashAt x M) : NashAt x (fun y => v y ᵥ* M y) := by
  simpa only [mulVec_transpose] using a.transpose.mulVec h

section
variable {U : Set (ι → ℂ)} {P : ComparisonFamily U e}

omit [DecidableEq ι] in
lemma hasNashDeRhamRow_coor {F : FilteredFrameFamily (ι → ℂ) e} (l : F.IsLocalHodgeFrame P x) (i) :
    HasNashDeRhamRow P x (fun y => F.coor y i) :=
  NashAt.pi fun j => l.nash.entries i j

end

lemma exists_unit_coor_submatrix_mul_of_dualFiltration_surjective {F : Frame e ℂ} {p : ℕ} {r : Matrix e n ℂ}
    (h : ∀ v, ∃ w ∈ dualFiltration F p, w ᵥ* r = v) :
    ∃ j : n → e, (∀ i, p ≤ F.degree (j i)) ∧ IsUnit (F.coor.submatrix j id * r) := by
  let M : Matrix {i // p ≤ F.degree i} n ℂ := F.coor.submatrix Subtype.val id * r
  have t : Submodule.span ℂ (Set.range M.row) = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨w,hw,rfl⟩ := h v
    exact dualFiltration_le_of_coor_mem F p ((Submodule.span ℂ (Set.range M.row)).comap r.vecMulLinear)
      (fun i hi => Submodule.subset_span (Set.mem_range_self (⟨i,hi⟩ : {i // p ≤ F.degree i}))) hw
  obtain ⟨j,ind⟩ := M.exists_independent_rows (q := n) (by
    rw [rank_eq_finrank_span_row, t]; simp)
  exact ⟨_,fun i => (j i).property, linearIndependent_rows_iff_isUnit.mp ind⟩

variable {U : Set (ι → ℂ)} {U' : Set (Option ι → ℂ)}
  {P : ComparisonFamily U n} {E : ComparisonFamily U' e} {F : FilteredFrameFamily (Option ι → ℂ) e}
  {r : Matrix e n ℂ} {v : (ι → ℂ) → n → ℂ}

omit [DecidableEq ι] in
theorem exists_lift_hasNashDeRhamRow {p : ℕ}
    (l : F.IsLocalHodgeFrame E (withLineCoordinate x 0))
    (sur : ∀ v, ∃ w ∈ dualFiltration (F.frame (withLineCoordinate x 0)) p, w ᵥ* r = v)
    (map : NashAt x (fun y => E.comparisonMatrix (withLineCoordinate y 0) * r * (P.comparisonMatrix y)⁻¹))
    (s : HasNashDeRhamRow P x v) :
    ∃ w, HasNashDeRhamRow E (withLineCoordinate x 0) w ∧ w (withLineCoordinate x 0) ∈ dualFiltration (F.frame (withLineCoordinate x 0)) p ∧
      (fun y => w (withLineCoordinate y 0) ᵥ* r) =ᶠ[𝓝 x] v := by
  classical
  obtain ⟨j,high,u⟩ := exists_unit_coor_submatrix_mul_of_dualFiltration_surjective sur
  let C (z) := (F.coor z).submatrix j id
  have row : NashAt (withLineCoordinate x 0) (fun z => C z * (E.comparisonMatrix z)⁻¹) :=
    l.nash.submatrix j id
  let M (y) := C (withLineCoordinate y 0) * r * (P.comparisonMatrix y)⁻¹
  have mn : NashAt x M := by
    refine ((row.comp_of_eq (nashAt_withLineCoordinate_zero x) rfl).matrix_mul map).congr
      (Eventually.of_forall fun y => ?_)
    dsimp only [M]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (C _) (E.comparisonMatrix _)⁻¹,
      nonsing_inv_mul (E.comparisonMatrix _) ((isUnit_iff_isUnit_det _).mp (E.comparison _).isUnit),
      Matrix.mul_one]
  have det : IsUnit (M x).det := by
    apply (isUnit_iff_isUnit_det _).mp
    have : IsUnit (P.comparisonMatrix x)⁻¹ := by
      rw [ComparisonFamily.comparisonMatrix, ← GeneralLinearGroup.coe_inv]
      exact Units.isUnit _
    exact u.mul this
  let b (y) := deRhamRow P v y ᵥ* (M y)⁻¹
  refine ⟨fun z => b (z ∘ some) ᵥ* C z, ?_, ?_, ?_⟩
  · have bn : NashAt x b := nashAt_vecMul s (mn.matrix_inv det)
    have lift : NashAt (withLineCoordinate x 0) (fun z => b (z ∘ some)) :=
      bn.comp_of_eq (NashAt.pi fun _ => NashAt.eval _) rfl
    exact (nashAt_vecMul lift row).congr (Eventually.of_forall fun _ => (vecMul_vecMul ..).symm)
  · intro i hi
    rw [vecMul_vecMul]
    refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
    exact coor_mem_dualFiltration (high k) _ hi
  · filter_upwards [mn.det.continuousAt.eventually_ne det.ne_zero] with y hy
    change b y ᵥ* C (withLineCoordinate y 0) ᵥ* r = v y
    have e : C (withLineCoordinate y 0) * r = M y * P.comparisonMatrix y := by
      unfold M
      rw [Matrix.mul_assoc, nonsing_inv_mul (P.comparisonMatrix y)
        ((isUnit_iff_isUnit_det _).mp (P.comparison y).isUnit), Matrix.mul_one]
    rw [vecMul_vecMul, e]
    dsimp only [b]
    rw [vecMul_vecMul, ← Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy), Matrix.one_mul, deRhamRow_mul_comparisonMatrix]

omit [DecidableEq e] [DecidableEq n] in
lemma iteratedCoordinateDerivative_withLineCoordinate_vecMul {w : (Option ι → ℂ) → e → ℂ} (h : AnalyticAt ℂ w (withLineCoordinate x 0))
    (eq : (fun y => w (withLineCoordinate y 0) ᵥ* r) =ᶠ[𝓝 x] v) (l : List ι) :
    (fun y => iteratedCoordinateDerivative (l.map some) w (withLineCoordinate y 0) ᵥ* r) =ᶠ[𝓝 x] iteratedCoordinateDerivative l v := by
  induction l with
  | nil => exact eq
  | cons i l ih =>
    rw [List.map_cons, iteratedCoordinateDerivative_cons, iteratedCoordinateDerivative_cons]
    refine EventuallyEq.trans ?_ (coordinateDerivative_congr ih i)
    filter_upwards [(nashAt_withLineCoordinate_zero x).continuousAt.eventually
      (analyticAt_iteratedCoordinateDerivative h (l.map some)).eventually_analyticAt] with y hy
    rw [← coordinateDerivative_comp_withLineCoordinate hy i]
    let L := r.vecMulLinear.toContinuousLinearMap
    have ha : DifferentiableAt ℂ (fun z => iteratedCoordinateDerivative (l.map some) w (withLineCoordinate z 0)) y :=
      DifferentiableAt.comp (f := fun z => withLineCoordinate z 0) y hy.differentiableAt (nashAt_withLineCoordinate_zero y).differentiableAt
    exact (DFunLike.congr_fun (L.hasFDerivAt.comp y ha.hasFDerivAt).fderiv _).symm

namespace JetSectionData

variable {d : Coords k e ι} (scan : JetSectionData E x d)
  (good : E.IsAnalytic) (hx : withLineCoordinate x 0 ∈ U')
local notation "see" => comparisonSeriesRow (E.comparison (withLineCoordinate x 0))

include scan good hx

lemma comparisonSeriesRow_word_mem_dualFiltration (tr : F.Transverse (withLineCoordinate x 0)) (hol : (F.curve (withLineCoordinate x)).Hol)
    (b : ℕ) (l : List (Option ι)) (m) {p} (cost : m + l.length ≤ p)
    {f} (s : HasNashDeRhamRow E (withLineCoordinate x 0) f)
    (st : ∀ᶠ z in 𝓝 (withLineCoordinate x 0), f z ∈ dualFiltration (F.frame z) p)
    {W} (read : see W = axisTaylorSeries x b f) (a : A) :
    see (d.word l (a • W)) ∈ dualFiltration (rescaledTaylorFrame hol b) m := by
  induction l using List.reverseRecOn generalizing p f W a with
  | nil =>
    rw [Coords.word, LinearMap.id_apply, comparisonSeriesRow_smul, read]
    simp only [List.length_nil, add_zero] at cost
    refine Submodule.smul_mem _ _ (dualFiltration_antitone _ cost ?_)
    have ha := s.analyticAt (good.analytic hx)
    have arc := analyticAt_rescale (analyticAt_withLineCoordinate x 0) b
    have center : withLineCoordinate x (b * (0:ℂ)) = withLineCoordinate x 0 := by rw [mul_zero]
    have t := arc.continuousAt.tendsto
    rw [center] at t
    exact taylorSeriesRow_mem_dualFiltration (ha.comp_of_eq arc center) (rescaleArc_hol hol b) (t.eventually st)
  | append_singleton l i ih =>
    have st' : ∀ᶠ z in 𝓝 (withLineCoordinate x 0), coordinateDerivative i f z ∈ dualFiltration (F.frame z) (p-1) :=
      (tr.row (s.analyticAt (good.analytic hx)) st).mono fun _ h => h (Pi.single i 1)
    have s' := s.of_coordinateDerivative good hx i
    obtain ⟨W',read'⟩ := scan.exists_comparisonRow _ s' b
    obtain ⟨a',op⟩ := d.deriv i a
    rw [Coords.word_append]
    change see (d.word l (d.op i (a • W))) ∈ _
    rw [op, scan.covariantDerivative_eq f s b i W W' read read', ← Nat.cast_smul_eq_nsmul A, smul_smul,
      map_add, comparisonSeriesRow_add]
    simp only [List.length_append, List.length_singleton] at cost
    exact Submodule.add_mem _ (ih (by omega) s' st' read' _) (ih (by omega) s st read _)

lemma word_withLineCoordinate_zero {f} (s : HasNashDeRhamRow E (withLineCoordinate x 0) f) {W} (read : see W = axisTaylorSeries x 0 f)
    (l : List (Option ι)) :
    d.word l W = 0 ∨
    ∃ w : List ι, w.map some = l ∧ see (d.word l W) = axisTaylorSeries x 0 (iteratedCoordinateDerivative l f) := by
  induction l with
  | nil => exact .inr ⟨[],rfl,read⟩
  | cons i l ih =>
    rw [Coords.word, LinearMap.comp_apply]
    obtain h | ⟨w,e,h⟩ := ih
    · left; rw [h, map_zero]
    have h' := s.of_iteratedCoordinateDerivative good hx l
    obtain ⟨W',read'⟩ := scan.exists_comparisonRow _ (h'.of_coordinateDerivative good hx i) 0
    rw [scan.covariantDerivative_eq _ h' 0 i _ W' h read']
    cases i with
    | none => left; exact zero_smul ..
    | some i =>
      rw [Option.elim_some, one_smul]
      exact .inr ⟨i :: w, by rw [List.map_cons, e],read'⟩

variable {D : Submodule ℂ (e → ℂ)} {κ m : ℕ}
  (loc : F.IsLocalHodgeFrame E (withLineCoordinate x 0)) (tr : F.Transverse (withLineCoordinate x 0))
  (s : ArcFiltrationDetector (F.curve (withLineCoordinate x)) D κ m)
include loc tr

lemma hasHighRows : s.HasHighRows (E.comparison (withLineCoordinate x 0)) d := by
  intro b i hi
  obtain ⟨W,read⟩ := scan.exists_comparisonRow _ (hasNashDeRhamRow_coor loc i) b
  exact ⟨W,read, fun w l =>
    scan.comparisonSeriesRow_word_mem_dualFiltration good hx tr s.hol b w _ (p := κ + (m + 1)) (by omega)
      (hasNashDeRhamRow_coor loc i) (Eventually.of_forall fun _ => coor_mem_dualFiltration hi) read⟩

theorem exists_filtrationProgram {I : Type} [Fintype I] [DecidableEq I] {b : FilteredTests e I}
    (amp : IncreasesOrder (projectedFramedConnection (E.comparison (withLineCoordinate x 0)) D d).zerothOrder s.tests b (m+1))
    (sur : ∀ v, ∃ w ∈ dualFiltration (F.frame (withLineCoordinate x 0)) (κ + (m + 1)), w ᵥ* r = v)
    (map : NashAt x (fun y => E.comparisonMatrix (withLineCoordinate y 0) * r * (P.comparisonMatrix y)⁻¹))
    (sv : HasNashDeRhamRow P x v) {J} (jet : ContainsJet x m v J) :
    ∃ (p : FiltrationProgram b) (target : e → ℂ), target ᵥ* r = v x ∧
      p.RealizesTarget (κ + (m + 1)) (κ + 1) target (J.comap r.vecMulLinear) := by
  obtain ⟨f,sf,hi,eq⟩ := exists_lift_hasNashDeRhamRow loc sur map sv
  obtain ⟨W,read⟩ := scan.exists_comparisonRow _ sf 0
  have an := sf.analyticAt (good.analytic hx)
  have mem : ComparisonSeriesRowIn (E.comparison (withLineCoordinate x 0)) D W := by
    intro n
    rw [read]
    have fx : f (withLineCoordinate x 0) ∈ D := s.eventually_filtration_bounds.self_of_nhds.1 hi
    rw [coeff_axisTaylorSeries an]
    cases n with
    | zero => exact D.smul_mem _ fx
    | succ n => simp
  obtain ⟨p,win⟩ := s.exists_filtrationProgram _ _ (scan.hasHighRows good hx loc tr s)
    amp W mem (J.comap r.vecMulLinear) (by
      intro l len
      obtain h | ⟨w,rfl,h⟩ := scan.word_withLineCoordinate_zero good hx sf read l
      · rw [h, comparisonSeriesRow_zero, show constant (0 : e → B) = 0 from funext (fun _ => map_zero _)]
        exact Submodule.zero_mem _
      · rw [h, constant_axisTaylorSeries]
        change _ ᵥ* r ∈ J
        rw [(iteratedCoordinateDerivative_withLineCoordinate_vecMul an eq w).eq_of_nhds]
        exact jet w (by simpa using len))
  rw [read, constant_axisTaylorSeries] at win
  exact ⟨p,_,eq.eq_of_nhds,win⟩

end JetSectionData

end OAI.NumberTheory.Transcendence.IteratedPeriods
