module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.Equations
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate
public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis
import all OAI.NumberTheory.Transcendence.IteratedPeriods.UniformDefiningTensors
import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.MumfordTate.A.DegreeBound
import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Line.Graph.Comparison
import OAI.NumberTheory.Transcendence.Groups.Group.GeneralLinearCoordinates
import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Chevalley

-- Reuse private jointGroup_cut (uniform set-theoretic cut by elimination on
-- words of conjugate tori).

/-!
# Uniform MT line and ideal generators

Uses IteratedPeriods.UniformDefiningTensors and OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Tester for a uniform-expression
line, and Reconstruction.Line.Graph for the ideal upgrade (Cartier).
Includes short adaptations: the cocharacter step in Cuts (allowing both
signs here), and Graph.exists_equations (tracking degree). This is on the
full MHS side, not using applications in PeriodRelations/work on algorithms.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.GeometricPeriods
namespace Yard

open Groups Matrix OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction
open Set

variable {n : Type} [DecidableEq n] [Fintype n]

public lemma basis {M : MHS n} {b} (h : Reach M b) :
    ∃ (w : n → ℤ) (g : GL n ℂ),
      (∀ j, (w j).natAbs ≤ b) ∧ M.mu = weightedBasisHom w g := by
  obtain ⟨g,i,e⟩ := glCols_of_iSup _ M.iSup_piece
  have hb j : (i j).1.natAbs ≤ b := h _ fun hbot => by
    have hz := e j
    rw [hbot, Submodule.mem_bot] at hz
    exact gl_mulVec_ne_zero g
      (show Pi.single j (1 : ℂ) ≠ 0 from fun q => by simpa using congrFun q j)
      (by simpa [mulVec_single_one] using hz)
  let w j := (i j).1
  have he : M.mu = weightedBasisHom w g := by
    refine MonoidHom.ext fun u => (eq_weightedBasisHom_iff ..).mpr fun j => ?_
    simp [w, MHS.mu_apply, M.action_mulVec _ (e j), hodgeChar_apply]
  exact ⟨w,g,hb,he⟩

lemma cut [RatGenMHS] {M : MHS n} {b} (h : Reach M b) :
    Test.Cut M.mt (A3.connectedBound (Fintype.card n) b) := by
  obtain ⟨w,g,hb,he⟩ := basis h
  rw [RatGenMHS.eq, he]
  simpa only [iUnion_const] using OAI.NumberTheory.Transcendence.IteratedPeriods.UniformTensors.cut_of_bounded_cocharacters
    (w := fun _ : Unit => w) (fun _ j => hb j) (fun _ => g)

lemma line_of {G : Subgroup (GL n ℂ)} {e}
    (h : Test.Line G e) : LineTest G e := by
  obtain ⟨v,r,p,f⟩ := Test.line_iff.mp h
  obtain ⟨v,rfl⟩ := isRationalPoint_vec_iff.mp r
  have hn : v ≠ 0 := by
    rintro rfl
    exact p (map_zero _)
  refine ⟨v,hn,f,fun {A} _ _ g =>
    ((Line.Graph.cuts hn hn f).points g).2.2.2.trans ?_⟩
  exact exists_congr (fun _ => eq_comm)

open Line.Graph MvPolynomial

set_option maxHeartbeats 300000 in
lemma uniform_degree (n : Type) [DecidableEq n] [Fintype n]
    (K : Type) [Field K] [CharZero K] [Algebra K ℂ] (e : TensorExpr) :
    ∃ d₀, ∀ (G : Subgroup (GL n ℂ)), LineTest G e →
      ∀ d, d₀ ≤ d → MarkedDegree G K d := by
  let s := (Set.univ : Set (GL n ℂ))
  obtain ⟨r,hr⟩ := IsNoetherian.noetherian (GLRelations K s)
  choose a ha using fun i j : (e.idx n) => modelCoords.surjective_subst K s
    ((e.eval (modelCoords.gl K s)).val i j)
  have hep {A : Type} [CommRing A] [Algebra K A] (g : GL n A) (i j : (e.idx n)) :
      aeval (glEntries g) (a i j) = (e.eval g).val i j := by
    let x : modelPoints K s A := ⟨g, by
      rw [modelPoints_univ K n (algebraMap K ℂ).injective]
      trivial⟩
    change aeval (glEntries x.val) _ = _
    rw [← modelPoints.eval_subst, ha]
    conv_rhs => change (e.eval x.val).val i j
    rw [← modelPoints.eval_gl x, ← TensorExpr.map_eval]
    rfl
  refine ⟨max (r.sup totalDegree)
    (Finset.univ.sup fun i : (e.idx n) => Finset.univ.sup fun j : (e.idx n) => (a i j).totalDegree),
    fun G h d hd => ?_⟩
  have ad i j : a i j ∈ restrictTotalDegree _ K d := by
    rw [mem_restrictTotalDegree]
    exact Finset.sup_le_iff.mp (Finset.sup_le_iff.mp ((le_max_right ..).trans hd)
      i (Finset.mem_univ i)) j (Finset.mem_univ j)
  obtain ⟨v,hv,t,-⟩ := h
  let w : (e.idx n) → K := algebraMap ℚ K ∘ v
  have ew : bar w ℂ = algebraMap ℚ ℂ ∘ v := by ext; simp [w, bar]
  have hw : w ≠ 0 := fun h => hv (funext fun i => (algebraMap ℚ K).injective
    ((congrFun h i).trans (map_zero _).symm))
  have ck : Cuts e w w G := cuts hw hw (by simp only [Line.Graph.vec, ew]; exact t)
  let b i := ∑ k, w k • a i k
  let p : (e.idx n) × (e.idx n) → MvPolynomial (Bool × n × n) K :=
    fun ij => w ij.1 • b ij.2 - w ij.2 • b ij.1
  have pe : Equations e w w p := by
    intro A _ _ g ij
    have evalb i : (aeval (glEntries g)) (b i) = Line.Graph.vec e w g i := by
      simp only [b, map_sum, map_smul, hep]
      simp only [Algebra.smul_def, Line.Graph.vec, mulVec, dotProduct, bar, Function.comp_apply]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
    simp only [p, map_sub, map_smul, evalb]
    simp only [Algebra.smul_def, wedge, bar, Function.comp_apply]
  have gen := ck.generates _ pe
  have gp : Ideal.span (range p) ≤ GLRelations K G := le_sup_right.trans gen.le
  have gu : GLRelations K s ≤ GLRelations K G := le_sup_left.trans gen.le
  refine le_antisymm (Ideal.span_le.mpr (fun _ h => h.1))
    (gen.ge.trans (sup_le (hr.ge.trans (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)))
  · exact fun f hf => Ideal.subset_span
      ⟨gu (hr.le (Ideal.subset_span hf)), (Finset.le_sup hf).trans ((le_max_left ..).trans hd)⟩
  rintro _ ⟨i,rfl⟩
  have hb j : b j ∈ restrictTotalDegree _ K d :=
    Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (ad j k))
  exact Ideal.subset_span
    ⟨gp (Ideal.subset_span (mem_range_self i)), (mem_restrictTotalDegree ..).mp
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hb _)) (Submodule.smul_mem _ _ (hb _)))⟩

public lemma uniform [RatGenMHS] (n : Type) [DecidableEq n] [Fintype n] (b : ℕ) :
    ∃ (e : TensorExpr) (d : ℕ), ∀ M : MHS n, Reach M b →
      LineTest M.mt e ∧ MarkedDegree M.mt ℚ d ∧ MarkedDegree M.mt ℂ d := by
  obtain ⟨e,h⟩ := Test.line_cut n (A3.connectedBound (Fintype.card n) b)
  obtain ⟨r,f⟩ := uniform_degree n ℚ e
  obtain ⟨s,g⟩ := uniform_degree n ℂ e
  refine ⟨e,max r s,fun M m => ?_⟩
  have t := line_of (h _ M.definedOver_mt (cut m))
  exact ⟨t, f _ t _ (le_max_left ..), g _ t _ (le_max_right ..)⟩

end Yard
end OAI.NumberTheory.Transcendence.GeometricPeriods
