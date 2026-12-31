module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import OAI.NumberTheory.Langlands.CAT0Mean
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import OAI.NumberTheory.Langlands.MeanProduct

/-! Uniform barycenters; stability by Lipschitz tests. -/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Geometry.Langlands

open Finset
open scoped BigOperators Classical

variable {X ι κ : Type} [MetricSpace X] [Nonempty X] [Fintype ι]

def bary (f : ι → X) : X := geoMean univ (fun _ => 1) f

variable [Nonempty ι] [CompleteSpace X] [CAT0 X]

theorem isGeoMean_bary (f : ι → X) : IsGeoMean univ (fun _ => 1) f (bary f) :=
  isGeoMean_geoMean (geoWeights_one univ_nonempty) f

theorem variance (f : ι → X) (y : X) :
    (𝔼 i, dist (f i) (bary f)^2) + dist (bary f) y ^ 2 ≤ 𝔼 i, dist (f i) y ^ 2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (univ : Finset ι).card by exact_mod_cast card_pos.mpr (univ_nonempty (α := ι)))
  rw [mul_add,← nsmul_eq_mul,card_smul_expect,← nsmul_eq_mul,← nsmul_eq_mul,card_smul_expect]
  simpa [geoEnergy,dist_comm] using (isGeoMean_bary f).variance y

theorem bary_near {f : ι → X} {x : X} {B : ℝ} (h : ∀ i, dist (f i) x ≤ B) :
    dist (bary f) x ≤ B := by
  have k := (isGeoMean_bary f).dist_le
    (isGeoMean_const (geoWeights_one univ_nonempty) x)
  simp at k
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card ι by exact_mod_cast (Fintype.card_pos (α := ι)))
  exact k.trans (by simpa using sum_le_sum (s := univ) (fun i _ => h i))

theorem bary_stable [Fintype κ] [Nonempty κ] {f : ι → X} {g : κ → X} {B : ℝ}
    (h : ∀ F : X → ℝ, (∀ x y, |F x - F y| ≤ dist x y) →
      (𝔼 i, F (f i)) - (𝔼 j, F (g j)) ≤ B) :
    dist (bary f) (bary g) ≤ B := by
  let a := bary f
  let b := bary g
  rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with e|pos
  · rw [show dist (bary f) (bary g) = 0 from e.symm]
    simpa using h (fun _ => 0) (by simp)
  have p : 0 < 2 * dist a b := by positivity
  let F (x) := dist x b ^ 2 - dist x a ^ 2
  specialize h (fun x => F x / (2 * dist a b)) (by
    intro x y
    rw [← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p]
    unfold F
    obtain ⟨h₁,h₂⟩ := abs_le.mp (CAT0.abs_quadrilateral x y a b)
    rw [abs_le]
    constructor <;> linarith)
  rw [← expect_div,← expect_div,← sub_div,div_le_iff₀ p] at h
  simp only [F,expect_sub_distrib] at h
  apply (mul_le_mul_iff_left₀ p).mp
  unfold a b at *
  linarith only [h,variance f (bary g),variance g (bary f),
    congrArg (·^2) (dist_comm (bary f) (bary g))]

/-- Any finitely many configurations of samples are represented
simultaneously in a finite-product CAT space, with continuous
affine projections also projecting the mean. -/
theorem bary_family {Y : Type} (x : Y → ι → X) (s : Finset Y) :
    ∃ (P : Type) (_ : MetricSpace P) (_ : Nonempty P) (_ : CAT0 P)
      (_ : CompleteSpace P) (z : ι → P) (π : Y → P → X),
      (∀ y, Continuous (π y)) ∧
      (∀ y a b t, π y (interp a b t) = interp (π y a) (π y b) t) ∧
      (∀ y ∈ s, (∀ i, π y (z i) = x y i) ∧ π y (bary z) = bary (x y)) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨X, inferInstance,inferInstance,inferInstance,inferInstance,
      fun _ => Classical.ofNonempty,fun _ => id,
      fun _ => continuous_id,fun _ _ _ _ => rfl,by simp⟩
  | @insert y s hy ih =>
    obtain ⟨P,_,_,_,_,z,π,c,a,e⟩ := ih
    let Q := WithLp 2 (X × P)
    let Z (i) : Q := WithLp.toLp 2 (x y i,z i)
    have : Nonempty Q := ⟨Z Classical.ofNonempty⟩
    have bz : bary Z = WithLp.toLp 2 (bary (x y),bary z) :=
      geoMean_prod (geoWeights_one univ_nonempty) _ _
    refine ⟨Q,inferInstance,inferInstance,inferInstance,inferInstance,Z,
      fun p => if p = y then (·.fst) else fun q => π p q.snd,fun p => ?_,?_,?_⟩
    · dsimp only [Q]; split <;> fun_prop
    · intro p u v t
      rw [interp_prodLp]
      dsimp only
      split
      · rfl
      · exact a _ _ _ _
    · intro p hp
      rw [bz]
      dsimp only
      split
      · subst p; exact ⟨fun _ => rfl,rfl⟩
      · exact e p ((mem_insert.mp hp).resolve_left ‹_›)

end OAI.NumberTheory.Langlands.Tensor.HeightProof
