module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shot
public import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Contact integration
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal
open OAI.NumberTheory.Langlands.TimeGroup

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Sky

variable (K : Sky) (p : Nat.Primes) (j : ℕ)

@[fun_prop] lemma continuous_disp : Continuous (K.disp p j) := by
  unfold disp
  fun_prop

@[simp] lemma time_disp (k : K.G) :
    (K.disp p j k).1.toAdd = j * Real.log p.val := by
  simp [disp]

@[simp] lemma scale_disp (k : K.G) :
    scale (K.disp p j k) = (p.val : ℝ)^j := by
  rw [scale, time_disp, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast p.prop.pos)]

lemma contact_eq_low (f g : Profile K.G) :
    K.contact p j f g = (⟨p, j, .low⟩ : Shot).contact K f g := rfl

end Sky

namespace Shot

open MeasureTheory.Langlands

variable (d : Shot) (K : Sky)

def factor : ℝ :=
  match d.start with
  | .low => Real.log d.p.val
  | .high => Real.log d.p.val / (d.p.val : ℝ)^d.j

lemma factor_pos : 0 < d.factor := by
  have hp : (1:ℝ) < d.p.val := by exact_mod_cast d.p.prop.one_lt
  unfold factor; split
  · exact Real.log_pos hp
  · exact div_pos (Real.log_pos hp) (pow_pos (one_pos.trans hp) _)

def jump (k : K.G) : K.Z :=
  match d.start with
  | .low => K.disp d.p d.j k
  | .high => (K.disp d.p d.j k)⁻¹

@[simp] lemma jump_flip (k : K.G) :
    d.flip.jump K k = (d.jump K k)⁻¹ := by
  unfold jump
  rw [flip_start, flip_p, flip_j]
  cases d.start
  · rfl
  · exact (inv_inv _).symm

@[fun_prop] lemma continuous_jump : Continuous (d.jump K) := by
  unfold jump
  cases d.start <;> dsimp <;> fun_prop

variable (f g : Profile K.G)

lemma integrable_jump (z : K.Z) :
    Integrable (fun k => g (z * d.jump K k)) (haarProb K.G) := by
  obtain ⟨C,hC⟩ := g.bdd
  exact Integrable.of_bound
    (g.measurable.comp (by fun_prop)).aestronglyMeasurable C (.of_forall fun _ => hC _)

lemma integrable_both :
    Integrable (fun x : K.Z × K.G => f x.1 * scale x.1 * g (x.1 * d.jump K x.2))
      (K.κ.prod (haarProb K.G)) := by
  obtain ⟨C,hC⟩ := g.bdd
  exact ((f.isSignal.mul_continuous continuous_scale).integrable.comp_fst _).mul_bdd
    (g.measurable.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => hC _)

lemma integrable_interaction :
    Integrable (fun k => f.interaction g (d.jump K k)) (haarProb K.G) :=
  (d.integrable_both K f g).integral_prod_right

lemma integrable_contact :
    Integrable (fun z => scale z * f z * ∫ k, g (z * d.jump K k) ∂haarProb K.G) K.κ := by
  simpa only [integral_const_mul, mul_comm _ (scale _)] using
    (d.integrable_both K f g).integral_prod_left

lemma integral_jump_eq :
    (∫ z, scale z * f z * (∫ k, g (z * d.jump K k) ∂haarProb K.G) ∂K.κ) =
    ∫ k, f.interaction g (d.jump K k) ∂haarProb K.G := by
  simp_rw [mul_comm (scale _) (f _), ← integral_const_mul]
  exact integral_integral_swap (d.integrable_both K f g)

lemma contact_eq_interaction :
    d.contact K f g = d.factor * ∫ k, f.interaction g (d.jump K k) ∂haarProb K.G := by
  rcases d with ⟨p,j,_|_⟩
  · rw [← integral_jump_eq]
    rfl
  · dsimp only [contact, factor, jump]
    simp_rw [Profile.interaction_inv, Sky.scale_disp, integral_const_mul]
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_pos hp j).ne']
    exact congrArg (Real.log p.val * ·) (integral_jump_eq ⟨p,j,.low⟩ K g f)

/-- The contact formula in either direction. -/
lemma contact_eq : d.contact K f g =
    d.factor * ∫ z, scale z * f z * (∫ k, g (z * d.jump K k) ∂haarProb K.G) ∂K.κ := by
  rw [contact_eq_interaction, integral_jump_eq]

lemma contact_nonneg : 0 ≤ d.contact K f g := by
  rw [contact_eq_interaction]
  exact mul_nonneg d.factor_pos.le (integral_nonneg fun _ => f.interaction_nonneg ..)

lemma area_nonneg {K : Sky} (X Y : Shape K) : 0 ≤ d.area X Y := d.contact_nonneg ..

variable {K} {f f' g g' : Profile K.G}

private lemma contact_mono_left (hf : f.toFun ≤ᵐ[K.κ] f'.toFun) :
    d.contact K f g ≤ d.contact K f' g := by
  rw [contact_eq, contact_eq]
  refine mul_le_mul_of_nonneg_left
    (integral_mono_ae (integrable_contact ..) (integrable_contact ..) ?_) d.factor_pos.le
  exact hf.mono fun z hz => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (scale_pos _).le) (integral_nonneg fun _ => g.nonneg _)

lemma contact_mono (hf : f.toFun ≤ᵐ[K.κ] f'.toFun) (hg : g.toFun ≤ᵐ[K.κ] g'.toFun) :
    d.contact K f g ≤ d.contact K f' g' := by
  refine (d.contact_mono_left hf).trans ?_
  rw [← contact_flip, ← contact_flip d K g']
  exact d.flip.contact_mono_left hg

lemma contact_congr (hf : f.toFun =ᵐ[K.κ] f'.toFun) (hg : g.toFun =ᵐ[K.κ] g'.toFun) :
    d.contact K f g = d.contact K f' g' :=
  le_antisymm (d.contact_mono hf.le hg.le) (d.contact_mono hf.ge hg.ge)

variable (K) (f f' g g')

@[simp] lemma contact_zero_left : d.contact K 0 g = 0 := by simp [contact_eq]

@[simp] lemma contact_zero_right : d.contact K f 0 = 0 := by
  rw [← contact_flip, contact_zero_left]

lemma contact_add_left :
    d.contact K (f+f') g = d.contact K f g + d.contact K f' g := by
  simp_rw [contact_eq_interaction, Profile.interaction_add_left, Pi.add_apply]
  rw [integral_add (integrable_interaction ..) (integrable_interaction ..), mul_add]

lemma contact_add_right :
    d.contact K f (g+g') = d.contact K f g + d.contact K f g' := by
  rw [← contact_flip, contact_add_left, contact_flip, contact_flip]

lemma contact_smul_left (c : ℝ≥0) :
    d.contact K (c • f) g = c * d.contact K f g := by
  rw [contact_eq, contact_eq, mul_left_comm (c:ℝ), ← integral_const_mul (c:ℝ)]
  simp only [Profile.smul_apply, mul_assoc, mul_left_comm (c:ℝ) (scale _)]

lemma contact_smul_right (c : ℝ≥0) :
    d.contact K f (c • g) = c * d.contact K f g := by
  rw [← contact_flip, contact_smul_left, contact_flip]

lemma contact_sum_left {ι : Type*} (s : Finset ι) (a : ι → Profile K.G) :
    d.contact K (∑ i ∈ s, a i) g = ∑ i ∈ s, d.contact K (a i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, contact_add_left, Finset.sum_insert hi, ih]

lemma contact_sum_right {ι : Type*} (s : Finset ι) (b : ι → Profile K.G) :
    d.contact K f (∑ i ∈ s, b i) = ∑ i ∈ s, d.contact K f (b i) := by
  rw [← contact_flip, contact_sum_left]
  simp only [contact_flip]

variable {K f g}

lemma contact_eq_const {c : ℝ}
    (h : ∀ᵐ z ∂K.κ, f z ≠ 0 → ∀ k, g (z * d.jump K k) = c) :
    d.contact K f g = d.factor * c * f.moment := by
  rw [contact_eq, mul_assoc, Profile.moment, ← integral_const_mul c]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [h] with z hz
  by_cases hf : f z = 0
  · simp [hf]
  · simp [hz hf, scale, mul_comm _ c]

end Shot
end OAI.NumberTheory.Langlands.GaloisReciprocity
