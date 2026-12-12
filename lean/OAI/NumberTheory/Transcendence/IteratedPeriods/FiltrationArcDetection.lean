module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AxisTaylorSeries
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FiniteFiltrationTests
public import OAI.NumberTheory.Transcendence.IteratedPeriods.RescaledFiltrations

/-!
# Detection by Hodge filtrations along an arc

An analytic arc whose high filtration separates rows induces a family of
formal tests. After order amplification these tests control the residue of a
marked row and give a finite filtration program.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis Schanuel.Flags Schanuel.Osculation Schanuel.Specialization
open PowerSeries Matrix Filter
open scoped Topology Matrix.Norms.Operator

variable {e ι : Type} [Fintype e] [DecidableEq e] {k : IntermediateField ℚ ℂ}

local notation "A" => PowerSeries k
local notation "B" => PowerSeries ℂ
local notation "liftA" => Schanuel.Osculation.lift

/-- The moving dual filtration separates constant rows and detects scalars on a fixed subspace. -/
structure ArcFiltrationDetector (F : Arc e) (D : Submodule ℂ (e → ℂ)) (κ m : ℕ) : Prop where
  hol : F.Hol
  eventually_filtration_bounds : ∀ᶠ z in 𝓝 0, dualFiltration (F.atPt z) (κ + (m + 1)) ≤ D ∧ D ≤ dualFiltration (F.atPt z) κ
  eq_zero_of_eventually_mem (v) : (∀ᶠ z in 𝓝 0, v ∈ dualFiltration (F.atPt z) (κ + 1)) → v = 0
  exists_scalar_of_vecMul_mem (M : Matrix e e ℂ) :
    (∀ᶠ z in 𝓝 0, ∀ v ∈ dualFiltration (F.atPt z) (κ + (m + 1)), v ᵥ* M ∈ dualFiltration (F.atPt z) (κ + 1)) →
    ∃ c : ℂ, ∀ v ∈ D, v ᵥ* M = c • v

namespace ArcFiltrationDetector

variable {F : Arc e} {D : Submodule ℂ (e → ℂ)} {κ m : ℕ} (s : ArcFiltrationDetector F D κ m)

def tests : FilteredTests e e where
  frames := Set.range (rescaledTaylorFrame s.hol)
  wirings := AddSubgroup.closure {1}

lemma intertwines {R : Type*} [CommRing R] (E : Matrix e e R) : s.tests.Intertwines E E :=
  FilteredTests.intertwines_of_generators (S := {1}) rfl (by simp)

lemma exists_seriesScalar_of_preserving (M : Matrix e e B)
    (test : ∀ b i, κ + (m + 1) ≤ F.degree i →
      (rescaledTaylorFrame s.hol b).coor i ᵥ* M ∈ dualFiltration (rescaledTaylorFrame s.hol b) (κ + 1)) :
    ∃ f : B, ∀ v, (∀ d, coeff d ∘ v ∈ D) → v ᵥ* M = f • v := by
  choose c hc using fun d => s.exists_scalar_of_vecMul_mem _ (eventually_vecMul_mem_dualFiltration_of_coeff_test s.hol M _ _ test d)
  refine ⟨PowerSeries.mk c, fun v hv => ?_⟩
  ext i d
  rw [Pi.smul_apply, smul_eq_mul, mul_comm (PowerSeries.mk c)]
  unfold vecMul dotProduct
  simp only [map_sum, coeff_mul_sum_range, coeff_mk]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    (congrFun (hc j _ (hv (d-j))) i).trans (mul_comm ..)

end ArcFiltrationDetector

/-! ## Projection in de Rham coordinates -/

lemma exists_vecMul_projection {R : Type*} [Field R] (D : Submodule R (e → R)) :
    ∃ M : Matrix e e R, (∀ v, v ᵥ* M ∈ D) ∧ (∀ v ∈ D, v ᵥ* M = v) := by
  obtain ⟨Q,h⟩ := D.exists_isCompl
  obtain ⟨M,hM⟩ := Matrix.toLinearMapRight'.surjective (D.projection Q h)
  change ∃ M : Matrix e e R, (∀ v, Matrix.toLinearMapRight' M v ∈ D) ∧
    (∀ v ∈ D, Matrix.toLinearMapRight' M v = v)
  refine ⟨M, ?_⟩
  rw [hM]
  exact ⟨fun v => (D.projectionOnto Q h v).property,
    fun v hv => Submodule.projection_apply_left h ⟨v,hv⟩⟩

section
variable (c : GL e ℂ) (D : Submodule ℂ (e → ℂ))

def ComparisonSeriesRowIn (v : e → A) : Prop :=
  ∀ n, coeff n ∘ comparisonSeriesRow c v ∈ D

variable (k) in
lemma exists_comparisonSeriesProjection :
    ∃ p : Module.End A (e → A),
    (∀ v, ComparisonSeriesRowIn c D (p v)) ∧ (∀ v, ComparisonSeriesRowIn c D v → p v = v) := by
  obtain ⟨M,mem,fix⟩ := exists_vecMul_projection ((D.restrictScalars k).comap (comparisonRow c))
  refine ⟨vecMulLinear (M.map C), fun v n => ?_, fun v h => ?_⟩
  · rw [coeff_comparisonSeriesRow, vecMulLinear_apply, coeff_vecMul_map_C]
    exact mem _
  · ext i n : 2
    have hn := h n
    rw [coeff_comparisonSeriesRow] at hn
    exact congrFun ((coeff_vecMul_map_C M v n).trans (fix _ hn)) i

variable (d : Coords k e ι)

def projectedFramedConnection : FramedConnection k e ι where
  coordinates := d
  sourceProjection := (exists_comparisonSeriesProjection k c D).choose
  toBetti := vecMulLinear (c.val.map C)

lemma comparisonSeriesRowIn_sourceProjection (v) : ComparisonSeriesRowIn c D ((projectedFramedConnection c D d).sourceProjection v) :=
  (exists_comparisonSeriesProjection k c D).choose_spec.1 v

lemma sourceProjection_eq_self (v) (h : ComparisonSeriesRowIn c D v) : (projectedFramedConnection c D d).sourceProjection v = v :=
  (exists_comparisonSeriesProjection k c D).choose_spec.2 v h

lemma zerothOrder_eq_comparisonSeriesRow (v) (h : ComparisonSeriesRowIn c D v) :
    (projectedFramedConnection c D d).zerothOrder v = comparisonSeriesRow c v := by
  rw [FramedConnection.zerothOrder_apply, sourceProjection_eq_self c D d v h]; rfl

lemma connectionWord_eq_comparisonSeriesRow (w v) (h : ComparisonSeriesRowIn c D v) (a : A) :
    (projectedFramedConnection c D d).connectionWord w (a • v) = comparisonSeriesRow c (d.word w.reverse (a • v)) := by
  rw [FramedConnection.connectionWord_apply, map_smul, sourceProjection_eq_self c D d v h]; rfl

lemma exists_comparisonSeriesRow_vecMul (T : Operator k e)
    (sm : ∀ (a : A) v, T (a • v) = liftA a • T v) :
    ∃ M : Matrix e e B, ∀ v, T v = comparisonSeriesRow c v ᵥ* M := by
  let S : Matrix e e B := .of fun i => T (Pi.single i 1)
  refine ⟨(c⁻¹).val.map C * S, fun v => ?_⟩
  rw [comparisonSeriesRow, vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv]
  simp
  have hv : v = ∑ i, v i • Pi.single i 1 := by
    funext i; simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp_rw [sm]
  funext i; rw [Finset.sum_apply]; rfl

end

/-! ## Series in subspaces -/

section
omit [Fintype e] [DecidableEq e] in
lemma taylorSeriesRow_congr {v w : ℂ → e → ℂ} (h : v =ᶠ[𝓝 0] w) :
    taylorSeriesRow v = taylorSeriesRow w :=
  funext fun i => taylorSeries_congr (h.mono fun _ eq => congrFun eq i)

omit [DecidableEq e] in
lemma taylorSeriesRow_vecMul {v : ℂ → e → ℂ} (h : AnalyticAt ℂ v 0)
    {M : ℂ → Matrix e e ℂ} (g : AnalyticAt ℂ M 0) :
    taylorSeriesRow (fun z => v z ᵥ* M z) = taylorSeriesRow v ᵥ* taylorMatrix M := by
  funext j
  have f := (analyticAt_pi_iff (f := fun i z => v z i)).mp h
  exact (taylorSeries_fun_sum (s := Finset.univ)
    (fun i _ => (f i).fun_mul (g.op_apply i j))).trans
    (Finset.sum_congr rfl fun i _ => taylorSeries_mul (f i) (g.op_apply i j))

end

lemma coeff_taylorSeriesRow_mem {v : ℂ → e → ℂ} (h : AnalyticAt ℂ v 0) {D : Submodule ℂ (e → ℂ)}
    (g : ∀ᶠ z in 𝓝 0, v z ∈ D) (d) : coeff d ∘ taylorSeriesRow v ∈ D := by
  obtain ⟨M,mem,fix⟩ := exists_vecMul_projection D
  rw [taylorSeriesRow_congr (show v =ᶠ[𝓝 0] fun z => v z ᵥ* M from
    g.mono fun _ hv => (fix _ hv).symm), taylorSeriesRow_vecMul h analyticAt_const, taylorMatrix_const,
    coeff_vecMul_map_C]
  exact mem _

lemma taylorSeriesRow_mem_dualFiltration {v : ℂ → e → ℂ} (h : AnalyticAt ℂ v 0) {F : Arc e} (f : F.Hol) {p}
    (g : ∀ᶠ z in 𝓝 0, v z ∈ dualFiltration (F.atPt z) p) :
    taylorSeriesRow v ∈ dualFiltration (taylorFrame f) p := by
  intro i hi
  rw [taylorFrame_mat, ← taylorSeriesRow_vecMul h (arc_mat f)]
  exact (taylorSeries_congr (g.mono fun _ hv => hv i hi)).trans (taylorSeries_zero _)

namespace ArcFiltrationDetector

variable {F : Arc e} {D : Submodule ℂ (e → ℂ)} {κ m : ℕ}
  (s : ArcFiltrationDetector F D κ m) (c : GL e ℂ) (d : Coords k e ι)

/-- The high coordinate rows for the Taylor frames come from inputs over k.
Connection words of length at most `m` preserve membership in the required
dual-filtration step on every scalar multiple over the power-series ring. -/
def HasHighRows : Prop :=
  ∀ (b : ℕ) i, κ + (m + 1) ≤ F.degree i →
    ∃ v : e → A, comparisonSeriesRow c v = (rescaledTaylorFrame s.hol b).coor i ∧
      ∀ w, w.length ≤ m → ∀ a : A, comparisonSeriesRow c (d.word w (a • v)) ∈ dualFiltration (rescaledTaylorFrame s.hol b) (κ + 1)

lemma comparisonSeriesRowIn_of_coor (b : ℕ) (i) (hi : κ + (m + 1) ≤ F.degree i)
    (v : e → A) (hv : comparisonSeriesRow c v = (rescaledTaylorFrame s.hol b).coor i) :
    ComparisonSeriesRowIn c D v := by
  have t : Tendsto (fun z : ℂ => b * z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_mul (b : ℂ)
  have ha : AnalyticAt ℂ (fun z => F.coor (b*z) i) 0 :=
    analyticAt_rescale (AnalyticAt.pi fun j => (arc_coor s.hol).op_apply i j) b
  intro n
  rw [hv]
  exact coeff_taylorSeriesRow_mem ha ((t.eventually s.eventually_filtration_bounds).mono fun _ h =>
    h.1 (coor_mem_dualFiltration hi)) n

theorem exists_detectsOperators (r : s.HasHighRows c d) :
    ∃ eye, DetectsOperators (projectedFramedConnection c D d) κ m s.tests eye := by
  let t := projectedFramedConnection c D d
  have inD (v) : ∀ n, coeff n ∘ t.zerothOrder v ∈ D := comparisonSeriesRowIn_sourceProjection c D d v
  refine ⟨fun G v =>
      (G ∈ s.tests.frames ∧ t.zerothOrder v ∈ dualFiltration G (κ + (m + 1))) ∧
      ∀ w, w.length ≤ m → ∀ a : A, t.connectionWord w (a • v) ∈ dualFiltration G (κ + 1), {
    one_mem_wirings := AddSubgroup.subset_closure (Set.mem_singleton _)
    frames_nonempty := Set.range_nonempty _
    high_test := fun _ _ h => h.1
    word_mem := fun w l _ _ h => h.2 w l
    zerothOrder_mem := ?_
    eq_zero_of_forall_mem := ?_
    scalar_of_preserving_tests := ?_
  }⟩
  · rintro _ ⟨b,rfl⟩ v
    exact (rescaledTaylorFrame_mem_dualFiltration_iff s.hol (t.zerothOrder v) κ).mpr
      (fun n => s.eventually_filtration_bounds.mono fun _ h => h.2 (inD v n)) b
  · intro x hx
    have h := (rescaledTaylorFrame_mem_dualFiltration_iff s.hol x (κ + 1)).mp (fun b => hx _ (Set.mem_range_self b))
    ext i n
    rw [Pi.zero_apply, map_zero]
    exact congrFun (s.eq_zero_of_eventually_mem _ (h n)) i
  · intro T sm ker test
    obtain ⟨M,hM⟩ := exists_comparisonSeriesRow_vecMul c T sm
    obtain ⟨f,hf⟩ := s.exists_seriesScalar_of_preserving M (by
      intro b i hi
      obtain ⟨v,hv,word⟩ := r b i hi
      have mem := s.comparisonSeriesRowIn_of_coor c b i hi v hv
      rw [← hv, ← hM]
      refine test _ v ⟨⟨Set.mem_range_self b, ?_⟩, fun w l a => ?_⟩
      · rw [zerothOrder_eq_comparisonSeriesRow c D d v mem, hv]
        exact coor_mem_dualFiltration hi
      · rw [connectionWord_eq_comparisonSeriesRow c D d w v mem]
        exact word _ (by simpa) a)
    refine ⟨f, LinearMap.ext fun v => ?_⟩
    calc
      T v = T (t.sourceProjection v) := by
        rw [← sub_eq_zero, ← map_sub]
        apply ker
        rw [map_sub, sourceProjection_eq_self c D d _ (comparisonSeriesRowIn_sourceProjection c D d v)]
        exact sub_self _
      _ = t.zerothOrder v ᵥ* M := hM (t.sourceProjection v)
      _ = _ := hf _ (inD v)

/-- Compilation after amplification (later files realize the program). -/
theorem exists_filtrationProgram [Finite ι] (r : s.HasHighRows c d)
    {I : Type} [Fintype I] [DecidableEq I] {b : FilteredTests e I}
    (amp : IncreasesOrder (projectedFramedConnection c D d).zerothOrder s.tests b (m+1))
    (mark : e → A) (inD : ComparisonSeriesRowIn c D mark)
    (J : Submodule ℂ (e → ℂ))
    (aim : ∀ w, w.length ≤ m → constant (comparisonSeriesRow c (d.word w mark)) ∈ J) :
    ∃ P : FiltrationProgram b, P.RealizesTarget (κ + (m + 1)) (κ + 1) (constant (comparisonSeriesRow c mark)) J := by
  obtain ⟨_,test⟩ := s.exists_detectsOperators c d r
  rw [← zerothOrder_eq_comparisonSeriesRow c D d mark inD]
  refine (test.controlsResidues amp mark J (fun w hw => ?_)).exists_finiteProgram
  rw [FramedConnection.connectionWord_apply, sourceProjection_eq_self c D d mark inD]
  exact aim _ (by simpa)

end ArcFiltrationDetector

end OAI.NumberTheory.Transcendence.IteratedPeriods
