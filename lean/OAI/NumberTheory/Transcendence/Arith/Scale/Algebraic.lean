module

public import OAI.NumberTheory.Transcendence.Arith.Scale.Quotient
public import OAI.NumberTheory.Transcendence.Fields.Core
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# Algebraic closure of the parameter field

The variant with varying number fields equals the (relative) algebraic closure.
As a consequence we can detect transcendence over the parameter field solely
by separation from light elements.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Scale

open Polynomial Filter Real IntermediateField

variable (σ : Scale)

private lemma light_minpoly {x : ℕ → qbar} (hx : σ.s.Portable x) (j : ℕ) :
    σ.Light (fun i ↦ ((minpoly ℚ (x i)).coeff j : ℂ)) := by
  obtain ⟨d, hd⟩ := hx.degree
  refine σ.moored_iff.mp ⟨(σ.s.heightO_map (algebraMap ℚ ℂ)
    (fun i ↦ (minpoly ℚ (x i)).coeff j)).mpr ?_, ⊥, inferInstance,
    .of_forall fun _ ↦ (⊥ : IntermediateField ℚ ℂ).algebraMap_mem _⟩
  refine σ.s.isBigO_smaller (((σ.s.isBigO_const (log 2)).add hx.height.bound).const_mul_left
    (d : ℝ)) (fun _ ↦ height_nonneg _) fun i ↦ ?_
  exact ((height_le_affineHeight (minpoly ℚ (x i)).finite_range_coeff j).trans
    (affineHeight_minpoly_le _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd i)
      (add_nonneg (log_nonneg (by norm_num)) (height_nonneg _)))

lemma S'_le_acl : σ.S' ≤ σ.S.acl := by
  intro a ha
  obtain ⟨x', hx', hxa'⟩ := mem_S'.mp ha
  obtain ⟨x, hx, he⟩ := hx'.floating.portable
  have hxa := hxa'.congr' he.symm
  obtain ⟨d, hd⟩ := hx.degree
  let t := Finset.range (d + 1)

  let c (j i : ℕ) : ℂ := (minpoly ℚ (x i)).coeff j
  have hc (j) : σ.Light (c j) := σ.light_minpoly hx j
  let b (j) : σ.S := ⟨_, mem_S.mpr ⟨_, hc j, (hc j).moderate.rep⟩⟩
  have hb (j) : σ.Rep (c j) (b j) := (hc j).moderate.rep
  refine mem_acl.mpr ⟨∑ j ∈ t, monomial j (b j), ?_, ?_⟩
  · intro h
    have hall : ∀ᶠ i in σ.ultra, ∀ j ∈ t, c j i = 0 := by
      refine (eventually_all_finset t).mpr fun j hj ↦
        (hc j).light'.negligible_iff.mp ((hb j).eq_zero.mp ?_)
      have h' : b j = 0 := by
        simpa only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hj,
          ite_true, coeff_zero] using congrArg (·.coeff j) h
      exact congrArg (fun a : σ.S ↦ (a : ℂ)) h'
    obtain ⟨i, hi⟩ := hall.exists
    have h1 := hi (minpoly ℚ (x i)).natDegree (Finset.mem_range.mpr (Nat.lt_succ_of_le (hd i)))
    have hm := minpoly.monic
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x i)).isIntegral
    simp [c, hm.coeff_natDegree] at h1
  · rw [map_sum]
    simp only [aeval_monomial]
    have hr : σ.Rep (fun i ↦ ∑ j ∈ t, c j i * (x i : ℂ) ^ j)
        (∑ j ∈ t, (b j : ℂ) * a ^ j) :=
      rep_sum (fun j _ ↦ (hb j).mul (hxa.pow j))

    refine hr.eq_of_eq σ.rep_zero (.of_forall fun i ↦ ?_)
    have hp : aeval (x i : ℂ) (minpoly ℚ (x i)) = 0 := by
      have e : minpoly ℚ (x i : ℂ) = minpoly ℚ (x i) :=
        minpoly.algHom_eq qbar.val qbar.val.injective (x i)
      rw [← e]
      exact minpoly.aeval _ _
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (hd i))] at hp
    simp only [Algebra.smul_def] at hp
    exact hp

lemma acl_S : σ.S.acl = σ.S' :=
  le_antisymm ((acl_mono σ.S_le).trans_eq (acl_eq_self _)) σ.S'_le_acl

lemma transcendental_iff {a : ℂ} :
    Transcendental σ.S a ↔ a ∉ σ.S' := by
  rw [← acl_S, mem_acl]
  rfl

lemma transcendental_of_sep {z : ℂ}
    (hz : ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d →
      exp (-C * (1 + height κ)) ≤ ‖z - κ‖) :
    Transcendental σ.S (σ.ι z) := by
  rw [transcendental_iff]
  intro h
  obtain ⟨x', hx', hxz'⟩ := mem_S'.mp h
  obtain ⟨x, hx, he⟩ := hx'.floating.portable
  have ht := ((σ.rep_const z).eq_iff_tiny (hxz'.congr' he.symm)).mp rfl
  obtain ⟨d, hd⟩ := hx.degree
  obtain ⟨C, hC, hz⟩ := hz d
  obtain ⟨D, hD, hh⟩ := σ.s.heightO_iff.mp hx.height
  refine σ.s.not_tiny_iff.mpr ⟨C * (1 + D), by positivity, ?_⟩ ht
  filter_upwards [hh, σ.s.tendsto.eventually (eventually_ge_atTop 1)] with i hi hi'
  refine le_trans (exp_le_exp.mpr ?_) (hz _ (hd i))
  rw [neg_mul, neg_mul, mul_assoc, add_mul, one_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (add_le_add hi' hi) hC.le

end OAI.NumberTheory.Transcendence.Arith.Scale
