/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.REval

/-!
# Syntax for internal discrete measure combinations
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

open Classical

namespace FMeasure

variable {I : Type*}

instance : Zero (FMeasure I) where
  zero := {
    eval := fun _ => 0
    eval_add := by simp
    eval_mul := by simp
    mono := fun _ => le_rfl
    finite_support := ⟨∅, fun _ _ _ => rfl⟩
  }

instance : Add (FMeasure I) where
  add μ ν := {
    eval := fun f => μ.eval f + ν.eval f
    eval_add := by intros; rw [eval_add,eval_add]; exact add_add_add_comm ..
    eval_mul := by intros; rw [eval_mul,eval_mul,mul_add]
    mono := fun h => add_le_add (μ.mono h) (ν.mono h)
    finite_support := by
      obtain ⟨s,hs⟩ := μ.finite_support
      obtain ⟨t,ht⟩ := ν.finite_support
      exact ⟨s ∪ t, fun f g h => congrArg₂ (· + ·)
        (hs f g fun _ hi => h _ (Finset.mem_union_left _ hi))
        (ht f g fun _ hi => h _ (Finset.mem_union_right _ hi))⟩
  }

/-- Scaling by nonnegative part. -/
def scale (a : ℝ) (μ : FMeasure I) : FMeasure I where
  eval f := max a 0 * μ.eval f
  eval_add := by intros; rw [eval_add,mul_add]
  eval_mul := by intros; rw [eval_mul,mul_left_comm]
  mono h := mul_le_mul_of_nonneg_left (μ.mono h) (le_max_right ..)
  finite_support := by
    obtain ⟨s,hs⟩ := μ.finite_support
    exact ⟨s, fun f g h => by rw [hs f g h]⟩

end FMeasure

namespace HMeasure

variable {I J : Obj}

instance : Zero (HMeasure I) := ⟨★(0)⟩
instance : Add (HMeasure I) := ⟨fun μ ν => ★(μ+ν)⟩
/-- Scaling by nonnegative part. -/
@[internal] def scale (a : ℝˢ) (μ : HMeasure I) : HMeasure I := ★(μ.scale a)

@[internal] def sum [HFinite J] (μ : J → HMeasure I) : HMeasure I :=
  bind (count (HFinset.univ J)) μ

@[simp] theorem mass_zero : mass (0 : HMeasure I) = 0 := by standardize; rfl

@[simp] theorem mass_add (μ ν : HMeasure I) :
    mass (μ + ν) = mass μ + mass ν := by standardize; rfl

@[simp] theorem mass_scale (a : ℝˢ) (μ : HMeasure I) :
    mass (scale a μ) = max a 0 * mass μ := by standardize; rfl

theorem mass_sum [Testable J] [HFinite J] {μ : J → HMeasure I} (h : Legal μ) :
    mass (sum μ) = hsum (fun j => mass (μ j)) := by
  obtain ⟨u,rfl⟩ := h.internal; standardize; rfl

theorem zero_eval (f : I → ℝˢ) : heval 0 f = 0 := by
  unfold heval; generalize opackOn _ f = g; standardize; rfl

@[simp] theorem supp_zero : supp (0 : HMeasure I) = ∅ := by
  standardize
  ext
  simp [FMeasure.mem_supp_iff]
  rfl

theorem supp_add (μ ν : HMeasure I) : supp (μ + ν) = supp μ ∪ supp ν := by
  standardize
  ext i
  simp only [FMeasure.mem_supp_iff_pos, Finset.mem_union]
  change 0 < μ.weight i + ν.weight i ↔ _
  have := μ.weight_nonneg i
  have := ν.weight_nonneg i
  grind

theorem supp_scale (a : ℝˢ) (μ : HMeasure I) : supp (scale a μ) ⊆ supp μ := by
  intro i
  rw [mem_supp, mem_supp]
  standardize; exact fun h => pos_of_mul_pos_right h (le_max_right ..)

theorem supp_sum [Testable J] [HFinite J] {μ : J → HMeasure I} (h : Legal μ) {i : I} :
    i ∈ supp (sum μ) ↔ ∃ j, i ∈ supp (μ j) := by
  obtain ⟨u,rfl⟩ := h.internal
  standardize
  let := Fintype.ofFinite J
  simp [FMeasure.mem_supp_iff, FMeasure.weight_bind, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => FMeasure.weight_nonneg _ _)]

@[simp] theorem supp_dirac (i : I) : supp (dirac i) = {i} := by
  standardize; ext j
  simp [FMeasure.mem_supp_iff, FMeasure.weight]

open Growth

theorem slim_iff (μ : HMeasure I) :
    SlimSupport μ ↔ (HFinset.card (supp μ) : ℝˢ) ≼ₐ[horizonH] 1 := by
  rw [← HFinset.hcard_sub,← testable_iff_card]
  exact ⟨fun _ => SlimSupport.test,fun h => ⟨h⟩⟩

instance : SlimSupport (0 : HMeasure I) := by
  rw [slim_iff,supp_zero]
  have : (HFinset.card (∅ : HFinset I) : ℝˢ) = 0 := by standardize; simp
  trop

instance (i : I) : SlimSupport (dirac i) := by
  rw [slim_iff,supp_dirac]
  have : (HFinset.card ({i} : HFinset I) : ℝˢ) = 1 := by standardize; simp
  trop

instance (μ ν : HMeasure I) [SlimSupport μ] [SlimSupport ν] : SlimSupport (μ+ν) := by
  rw [slim_iff,supp_add]
  have : (HFinset.card (supp μ ∪ supp ν) : ℝˢ) ≤
      (HFinset.card (supp μ) : ℝˢ) + HFinset.card (supp ν) := by
    standardize; exact_mod_cast Finset.card_union_le ..
  trop only [this,(slim_iff μ).mp inferInstance,(slim_iff ν).mp inferInstance]

instance (a : ℝˢ) (μ : HMeasure I) [SlimSupport μ] : SlimSupport (scale a μ) := by
  rw [slim_iff]
  have e := supp_scale a μ
  have : (HFinset.card (supp (scale a μ)) : ℝˢ) ≤ HFinset.card (supp μ) := by
    standardize with e
    exact_mod_cast Finset.card_le_card e
  trop only [this,(slim_iff μ).mp inferInstance]

theorem slim_sum [Testable J] [HFinite J] {μ : J → HMeasure I} [∀ j, SlimSupport (μ j)]
    (h : Legal μ) : SlimSupport (sum μ) := by
  obtain ⟨u,rfl⟩ := h.internal
  let B := opack (fun j => SupportObj (u j))
  have eB : ∀ j, ieval B j = SupportObj (u j) := by unfold B; standardize; exact fun _ => rfl
  have : ∀ j, Testable (ieval B j) := fun j => by rw [eB]; exact SlimSupport.test
  have b := testable_card (ISigma B)
  have e : ∀ i ∈ supp (sum u), ∃ j, i ∈ supp (u j) :=
    fun i => (supp_sum (μ:=u) (by legal)).mp
  have x : (HFinset.card (supp (sum u)) : ℝˢ) ≤ hcard (ISigma B) := by
    unfold B
    standardize with e
    -- compare by injection
    apply Nat.cast_le.mpr
    have size (s : Finset I) : s.card = Nat.card s := by simp
    rw [size]
    choose f hf using e
    apply Nat.card_le_card_of_injective
      (fun i => ⟨f i.val i.property,i.val,hf i.val i.property⟩)
    exact fun _ _ p => Subtype.ext (congrArg (fun v => v.2.val) p)
  rw [slim_iff]
  trop only [x,b]

end HMeasure

end OAI.NumberTheory.RankCircuits.NSA
