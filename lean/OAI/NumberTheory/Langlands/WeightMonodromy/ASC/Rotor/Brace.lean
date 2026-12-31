module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PatchDegree
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Patching at finitely many coprime places on complete forms

We need to install an actual form even for references in the metric
completion of the local system. Patching is Lipschitz from bounded
chambers, by order and degree, so extends. This file proves the
cut-degree formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith
open scoped Ac ENNReal

variable {R : Arith} {ι : Type} (p : ι → R.Place)

/-- Places pairwise coprime. -/
def Distinct : Prop := Pairwise (fun i j => (p i).Coprime (p j))

variable [Fintype ι] {p}

theorem Distinct.univ (hp : Distinct p) :
    ((Finset.univ : Finset ι) : Set ι).Pairwise (fun i j => (p i).Coprime (p j)) :=
  fun _ _ _ _ h => hp h

theorem Distinct.patch_mono (hp : Distinct p) (A : R.Bundle) :
    Monotone (fun x => A.patch p x Finset.univ) := by
  intro x y h
  exact (A.patch_edges p x).le (A.patch_edges p y) hp.univ
    (by simp) (fun i _ => by simpa using h i)

theorem Distinct.patch_edist (hp : Distinct p) (A : R.Bundle)
    (x y : ∀ i, (p i).Lat A) :
    edist (A.patch p x Finset.univ) (A.patch p y Finset.univ) ≤
      ENNReal.ofReal (∑ i, (p i).weight * rdist (x i) (y i)) := by
  let f := fun z => A.patch p z Finset.univ
  have hx : f (x ⊓ y) ≤ f x := hp.patch_mono A inf_le_left
  have hy : f (x ⊓ y) ≤ f y := hp.patch_mono A inf_le_right
  change edist (f x) (f y) ≤ _
  apply (edist_triangle _ (f (x ⊓ y)) _).trans
  rw [edist_comm, Form.edist_of_le hx, Form.edist_of_le hy, ← ENNReal.ofReal_add]
  · dsimp only [f]
    simp_rw [A.deg_patch _ hp.univ]
    simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_sub_sub_cancel_right,
      ← Finset.sum_add_distrib]
    apply le_of_eq
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rdist, gap, gap, inf_comm (y i), Pi.inf_apply, Place.Lat.rank_eq,
      Place.Lat.rank_eq, Place.Lat.rank_eq]
    field_simp [(p i).weight_pos.ne']
    ring
  · exact sub_nonneg.mpr (Form.deg_mono hx)
  · exact sub_nonneg.mpr (Form.deg_mono hy)

theorem Distinct.patch_uc (hp : Distinct p) (A : R.Bundle) :
    UniformContinuous (fun x => A.patch p x Finset.univ) := by
  let C : NNReal := ⟨∑ i, (p i).weight * √A.rank,
    Finset.sum_nonneg fun i _ => mul_nonneg (p i).weight_pos.le (Real.sqrt_nonneg _)⟩
  apply LipschitzWith.uniformContinuous (K := C)
  intro x y
  rw [edist_dist x y, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  refine (hp.patch_edist A x y).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show (C : ℝ) = ∑ i, (p i).weight * √A.rank from rfl, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (p i).weight_pos.le
  exact (BTMetric.rdist_le_dist ..).trans (mul_le_mul_of_nonneg_left
    (dist_le_pi_dist x y i) (Real.sqrt_nonneg _))

variable (p) [LMS.CompletionTheory.{0}] (A : Row R.B)

omit [Fintype ι] in
theorem pts_dense : DenseRange (fun x : ∀ i, (p i).Lat A.bdl => fun i => (x i).pt) :=
  DenseRange.piMap (fun i => (p i).denseRange_pt A)

set_option backward.isDefEq.respectTransparency.types false in
theorem pts_ind :
    IsUniformInducing (fun x : ∀ i, (p i).Lat A.bdl => fun i => (x i).pt) := by
  apply AntilipschitzWith.isUniformInducing (K := ⟨√A.dim, Real.sqrt_nonneg _⟩)
  · refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    change _ ≤ √A.dim * _
    rw [← div_le_iff₀' (Real.sqrt_pos.2 A.dim_pos), ← Place.Lat.dist_pt]
    exact dist_le_pi_dist (fun i => (x i).pt) (fun i => (y i).pt) i
  · exact uniformContinuous_pi.mpr (fun i =>
      Place.Lat.isUniformEmbedding_pt.uniformContinuous.comp (uniformContinuous_pi.mp uniformContinuous_id i))

/-- Patch in the metric completion of local chambers. -/
def brace : (∀ i, (p i).system A) → Form A.bdl.gen :=
  ((pts_ind p A).isDenseInducing (pts_dense p A)).extend
    (fun x => A.bdl.patch p x Finset.univ)

variable {p} (hp : Distinct p)
include hp

theorem Distinct.brace_pt (x : ∀ i, (p i).Lat A.bdl) :
    brace p A (fun i => (x i).pt) = A.bdl.patch p x Finset.univ :=
  uniformly_extend_of_ind (pts_ind p A) (pts_dense p A) (hp.patch_uc A.bdl) x

theorem Distinct.brace_zero : brace p A 0 = A.bdl.form := by
  change brace p A (fun _ => 0) = _
  simpa only [Place.Lat.pt_zero, A.bdl.patch_zero hp.univ] using
    hp.brace_pt A (fun _ => 0)

variable [FormComplete R]

theorem Distinct.brace_cont : Continuous (brace p A) :=
  (uniformContinuous_uniformly_extend (pts_ind p A) (pts_dense p A)
    (hp.patch_uc A.bdl)).continuous

theorem Distinct.brace_d (z : ∀ i, (p i).system A) (u : A.bdl.Cut)
    (Δ : ∀ i, (p i).system A → ℝ) (hc : ∀ i, Continuous (Δ i))
    (hd : ∀ i (x : (p i).Lat A.bdl), x.form.d u = A.bdl.form.d u + (Δ i x.pt : EReal)) :
    (brace p A z).d u = A.bdl.form.d u + ((∑ i, Δ i (z i) : ℝ) : EReal) := by
  refine (pts_dense p A).induction_on z ?_ (fun x => ?_)
  · apply isClosed_eq
    · exact (Form.continuous_d u).comp (hp.brace_cont A)
    · have hsum : Continuous (fun w : ∀ i, (p i).system A => ∑ i, Δ i (w i)) :=
        continuous_finsetSum _ (fun i _ => (hc i).comp (continuous_apply i))
      cases A.bdl.form.d u with
      | bot => simp [continuous_const]
      | top => simp [continuous_const]
      | coe _ =>
        simp_rw [← EReal.coe_add]
        exact continuous_coe_real_ereal.comp (continuous_const.add hsum)
  · rw [hp.brace_pt]
    exact A.bdl.d_patch x hp.univ u _ (fun i _ => hd i _)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
