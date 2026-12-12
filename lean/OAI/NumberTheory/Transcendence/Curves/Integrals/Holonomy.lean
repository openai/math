module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Basic
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Shuffle
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsCore

/-!
# Iterated-integral holonomy

Using the differential equation we prove shuffle and concatenation formulas.
We also show how to reduce integrals to those in forms from a de Rham basis.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {C α : Type*} [TopologicalSpace C] [Plots C] {x y z : C}

/-- Packaged iterated integrals for an alphabet of one-forms. -/
def holonomy (b : Bound) (ω : α → OneForm C) (γ : πpath x y) : Series ℂ α b :=
  .of (fun l => iteratedIntegral γ (l.map ω))

theorem holonomy_apply {b : Bound} (ω : α → OneForm C) (γ : πpath x y) {l : List α}
    (hl : b.Allows l.length) :
    holonomy b ω γ l = iteratedIntegral γ (l.map ω) :=
  Series.of_apply _ hl

@[simp] theorem trunc_holonomy {b c : Bound} (h : b ≤ c) (ω : α → OneForm C)
    (γ : πpath x y) :
    Series.trunc h (holonomy c ω γ) = holonomy b ω γ :=
  Series.trunc_of ..

variable [IsAnalyticCurve C]

/-! ## Shuffle -/

private theorem iteratedDeriv_multi (γ : πpath x y)
    (ω : OneForm C) (l : List (List (OneForm C))) :
    HasPathDerivAt
      (fun _ δ => (l.map fun w => iteratedIntegral δ (ω :: w)).sum) γ
      (fun p z => ω.eval p z * (l.map (iteratedIntegral γ)).sum) := by
  induction l with
  | nil => simp; exact .const ..
  | cons w l ih =>
    simpa only [List.map_cons, List.sum_cons, mul_add] using (iteratedIntegral_deriv_cons γ ω w).add ih

theorem iteratedIntegral_shuffle (γ : πpath x y) :
    IsShuffle (iteratedIntegral γ) := by
  refine ⟨iteratedIntegral_nil γ, ?_⟩
  intro u v
  induction u, v using shuffles_induction generalizing y with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v ih₁ ih₂ =>
    rw [shuffleSum_cons_cons]
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, (iteratedIntegral_deriv_cons ..).mul (iteratedIntegral_deriv_cons ..)⟩
    refine ((iteratedDeriv_multi ..).add (iteratedDeriv_multi ..)).congr ?_
    intro p t _ _
    have h₁ := ih₁ γ
    have h₂ := ih₂ γ
    unfold shuffleSum at h₁ h₂
    rw [h₁, h₂]
    ring

theorem holonomy_shuffle (ω : α → OneForm C) (γ : πpath x y) :
    IsShuffle (holonomy .top ω γ) := by
  rw [show ⇑(holonomy .top ω γ) = fun w => iteratedIntegral γ (w.map ω) from
    funext (fun _ => holonomy_apply _ _ trivial)]
  exact (iteratedIntegral_shuffle γ).pull _

@[simp] theorem holonomy_nil (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    holonomy b ω γ [] = 1 := by simp [holonomy_apply]

@[simp] theorem aug_holonomy (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    Series.aug (holonomy b ω γ) = 1 :=
  holonomy_nil ..

@[simp] theorem holonomy_refl (b : Bound) (ω : α → OneForm C) (x : C) :
    holonomy b ω (.refl x) = 1 := by
  ext l hl
  rw [holonomy_apply _ _ hl]
  cases l <;> simp

variable {b : Bound} (ω : α → OneForm C)

theorem holonomy_deriv_cons (γ : πpath x y)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => holonomy b ω δ (a :: l)) γ
      (fun p z => (ω a).eval p z * holonomy b ω γ l) := by
  simp_rw [holonomy_apply _ _ hl,
    holonomy_apply _ _ (hl.mono (Nat.le_succ l.length))]
  exact iteratedIntegral_deriv_cons ..

/-! ## Concatenation -/

theorem holonomy_mul_deriv_cons (γ : πpath x y) (R : Series ℂ α b)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => (holonomy b ω δ * R) (a :: l)) γ
      (fun p z => (ω a).eval p z * (holonomy b ω γ * R) l) := by
  simp only [Series.mul_apply _ _ hl, Series.mul_apply _ _ (hl.mono (Nat.le_succ l.length)),
    Series.sum_splits_cons, holonomy_nil, one_mul, Finset.mul_sum, ← mul_assoc]
  refine ((HasPathDerivAt.const γ _).add (HasPathDerivAt.sum
    (ω := fun i p z => ((ω a).eval p z * holonomy b ω γ i.1) * R i.2) ?_)).congr ?_
  · intro i hi
    refine (holonomy_deriv_cons ω γ a i.1 ?_).mul_const _
    have := Series.split_lengths hi
    exact hl.mono (by simp only [List.length_cons]; omega)
  · intro _ _ _ _
    rw [zero_add]

/-- Uniqueness for the holonomy differential equation, with arbitrary initial value. -/
theorem holonomy_unique
    (F : PathFn x (Series ℂ α b))
    (hnil : ∀ ⦃y⦄ (γ : πpath x y), F γ [] = F (.refl x) [])
    (h : ∀ ⦃y⦄ (γ : πpath x y) a l, b.Allows (a :: l).length →
      HasPathDerivAt (fun _ δ => F δ (a :: l)) γ (fun p z => (ω a).eval p z * F γ l))
    (γ : πpath x y) :
    F γ = holonomy b ω γ * F (.refl x) := by
  ext l hl
  induction l generalizing y with
  | nil => simpa using hnil γ
  | cons a l ih =>
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, h γ a l hl, (holonomy_mul_deriv_cons ω γ _ a l hl).congr
        (fun _ _ _ _ => by rw [ih γ (hl.mono (Nat.le_succ l.length))])⟩

theorem holonomy_trans (b : Bound) (ω : α → OneForm C)
    (γ : πpath x y) (δ : πpath y z) :
    holonomy b ω (γ.trans δ) = holonomy b ω δ * holonomy b ω γ := by
  simpa using holonomy_unique ω (fun _ p => holonomy b ω (γ.trans p))
    (fun _ _ => by simp) (fun _ _ _ _ hl => (holonomy_deriv_cons ω _ _ _ hl).along) δ

theorem holonomy_isUnit (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    IsUnit (holonomy b ω γ) := by
  exact ⟨⟨holonomy b ω γ, holonomy b ω γ.symm, by rw [← holonomy_trans]; simp,
    by rw [← holonomy_trans]; simp⟩, rfl⟩

theorem iteratedIntegral_trans (γ : πpath x y) (δ : πpath y z) (l) :
    iteratedIntegral (γ.trans δ) l =
      ∑ p ∈ Series.splits l, iteratedIntegral δ p.1 * iteratedIntegral γ p.2 := by
  have h := congrArg (fun g : Words ℂ (OneForm C) => g l) (holonomy_trans .top id γ δ)
  simpa [Series.mul_apply, holonomy_apply] using h

theorem holonomy_map {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
    (b : Bound) (ω : α → OneForm D)
    (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x) :
    holonomy b ω (γ.map f) = holonomy b (fun i => OneForm.pull f hf (ω i)) γ := by
  ext _ hl
  rw [holonomy_apply _ _ hl, iteratedIntegral_map _ _ hf,
    List.map_map, holonomy_apply _ _ hl]
  rfl

/-! ## Integration by parts -/

open OneForm (d mul)

section

variable (f : C → ℂ) (hf : ∀ x, HolAt f x) (τ η : OneForm C)

theorem parts_head (γ : πpath x y) (l) :
    iteratedIntegral γ (d f hf :: η :: l) =
      f y * iteratedIntegral γ (η :: l) - iteratedIntegral γ (mul f hf η :: l) := by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    refine ⟨_, iteratedIntegral_deriv_cons ..,
      (((pathDeriv_of_hol f hf _).mul (iteratedIntegral_deriv_cons ..)).sub
        (iteratedIntegral_deriv_cons ..)).congr ?_⟩
    intro p t e _
    rw [OneForm.mul_eval, e, mul_assoc]
    ring

theorem parts_tail (γ : πpath x y) (u) :
    iteratedIntegral γ (u ++ [τ, d f hf]) =
      iteratedIntegral γ (u ++ [mul f hf τ]) - f x * iteratedIntegral γ (u ++ [τ]) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((single_deriv ..).sub ((single_deriv ..).const_mul _)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval, e, single_d]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub ((iteratedIntegral_deriv_cons ..).const_mul _)).congr ?_⟩
      intro p t _ _
      rw [ih]
      ring

theorem parts_inner (γ : πpath x y) (u l) :
    iteratedIntegral γ (u ++ τ :: d f hf :: η :: l) =
      iteratedIntegral γ (u ++ mul f hf τ :: η :: l) -
        iteratedIntegral γ (u ++ τ :: mul f hf η :: l) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval, e, parts_head]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr ?_⟩
      intro p t _ _
      rw [ih, mul_sub]

end
end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic KaehlerDifferential

/-! ## Reduction to a de Rham spanning set -/

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  {α : Type*} {ω : α → Ω[A⁄k]}

@[elab_as_elim]
theorem spanning_diff_induction
    (h : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    {motive : Ω[A⁄k] → Prop} (letter : ∀ a, motive (ω a)) (exactForm : ∀ a, motive (D k A a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (c : k) a, motive a → motive (c • a))
    (η : Ω[A⁄k]) : motive η := by
  have choose (z : HdR k A) : ∃ a, classOf k A a = z ∧ motive a := by
    have hz : z ∈ Submodule.span k (Set.range (fun a => classOf k A (ω a))) := h.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨a, rfl⟩ := e
      exact ⟨ω a, rfl, letter _⟩
    | zero => exact ⟨0, map_zero _, by simpa using exactForm 0⟩
    | add _ _ _ _ i j =>
      obtain ⟨a, rfl, ha⟩ := i; obtain ⟨b, rfl, hb⟩ := j
      exact ⟨_, map_add _ _ _, add _ _ ha hb⟩
    | smul c _ _ i =>
      obtain ⟨a, rfl, ha⟩ := i
      exact ⟨_, map_smul _ _ _, smul _ _ ha⟩
  obtain ⟨a, e, ha⟩ := choose (classOf k A η)
  obtain ⟨b, hb⟩ := (Submodule.Quotient.eq (LinearMap.range (D k A).toLinearMap)).mp e.symm
  change D k A b = η - a at hb
  simpa only [hb, sub_add_cancel] using add _ _ (exactForm b) ha

section
variable {ι : k →+* ℂ} [IsAnalyticCurve (Sol ι A)] {x y : Sol ι A}

/-- Iterated integrals of regular forms at fixed endpoints, retaining only
the path as argument. -/
def regularPathFn (x y : Sol ι A) (w : List Ω[A⁄k]) : πpath x y → ℂ :=
  fun γ => iteratedIntegral γ (w.map (oneForm ι))

private theorem shorter_exact
    (M : AddSubgroup (πpath x y → ℂ))
    (hx : ∀ a, ∀ z ∈ M, (x a : ℂ) • z ∈ M)
    (hy : ∀ a, ∀ z ∈ M, (y a : ℂ) • z ∈ M)
    (u v : List Ω[A⁄k])
    (h : ∀ w : List Ω[A⁄k], w.length ≤ u.length + v.length → regularPathFn x y w ∈ M)
    (a : A) :
    regularPathFn x y (u ++ D k A a :: v) ∈ M := by
  rcases u.eq_nil_or_concat with rfl | ⟨u, b, rfl⟩
  · cases v with
    | nil =>
      have := h [] (by simp)
      convert M.sub_mem (hy a _ this) (hx a _ this) using 1
      funext γ
      simp [regularPathFn, oneForm_D, single_d]
    | cons c v =>
      convert M.sub_mem (hy a _ (h (c :: v) (by simp))) (h (a • c :: v) (by simp)) using 1
      funext γ
      simp [regularPathFn, oneForm_D, oneForm_smul, parts_head]
  · cases v with
    | nil =>
      convert M.sub_mem (h (u ++ [a • b]) (by simp)) (hx a _ (h (u ++ [b]) (by simp))) using 1
      funext γ
      simp [List.concat_eq_append, regularPathFn, oneForm_D, oneForm_smul, parts_tail]
    | cons c v =>
      convert M.sub_mem (h (u ++ a • b :: c :: v) (by simp; omega))
        (h (u ++ b :: a • c :: v) (by simp; omega)) using 1
      funext γ
      simp [List.concat_eq_append, regularPathFn, oneForm_D, oneForm_smul, parts_inner]

theorem regularPathFn_mem
    (M : AddSubgroup (πpath x y → ℂ))
    (hx : ∀ a, ∀ z ∈ M, (x a : ℂ) • z ∈ M)
    (hy : ∀ a, ∀ z ∈ M, (y a : ℂ) • z ∈ M)
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ)
    (h : ∀ w : List α, w.length ≤ n → regularPathFn x y (w.map ω) ∈ M)
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) :
    regularPathFn x y l ∈ M := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = [] := by simpa using hl
    exact h [] hl
  | succ n ih =>
    suffices hs : ∀ w : List α, w.length + l.length ≤ n+1 →
        regularPathFn x y (w.map ω ++ l) ∈ M from hs [] (by simpa)
    clear hl
    induction l with
    | nil => intro w hw; simpa using h w hw
    | cons η v ihv =>
      intro w hw
      rw [List.length_cons] at hw
      induction η using spanning_diff_induction hω with
      | letter a => simpa using ihv (w ++ [a]) (by simp; omega)
      | exactForm a =>
        refine shorter_exact M hx hy _ _ (fun w' h' => ih
          (fun z hz => h z (Nat.le_succ_of_le hz)) w' ?_) a
        rw [List.length_map] at h'
        omega
      | add a b ha hb =>
        convert M.add_mem ha hb using 1
        funext
        simp [regularPathFn, iteratedIntegral_add]
      | smul c a ha =>
        convert hx (algebraMap k A c) _ ha using 1
        funext
        simp [regularPathFn, iteratedIntegral_smul, map_smulₛₗ]

/-- Iterated integrals of regular forms reduce over the ground field
to those on de Rham generators, without increasing the length. -/
theorem iteratedIntegral_reduction
    (hx : ∀ a, x a ∈ Set.range ι) (hy : ∀ a, y a ∈ Set.range ι)
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ) [Fintype (Word α n)]
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) :
    ∃ c : Word α n → k, ∀ γ : πpath x y,
      iteratedIntegral γ (l.map (oneForm ι)) =
        ∑ w, ι (c w) * holonomy (.fin n) (fun a => oneForm ι (ω a)) γ w := by
  let H := holonomy (x := x) (y := y) (.fin n) (fun a => oneForm ι (ω a))
  let := ι.toAlgebra
  let g : (Word α n → k) →ₗ[k] (πpath x y → ℂ) :=
    { toFun := fun c γ => ∑ w, c w • H γ w
      map_add' := fun _ _ => by funext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by funext; simp [Finset.smul_sum, mul_smul] }
  let M := (LinearMap.range g).toAddSubgroup
  have S (c : ℂ) (hc : c ∈ Set.range ι) : ∀ z ∈ M, c • z ∈ M := by
    obtain ⟨c, rfl⟩ := hc
    exact fun z hz => (LinearMap.range g).smul_mem c hz
  have : regularPathFn x y l ∈ M := by
    refine regularPathFn_mem M (fun a => S _ (hx a)) (fun a => S _ (hy a)) hω n ?_ l hl
    intro w hw
    classical
    refine ⟨fun v => if v = ⟨w, hw⟩ then 1 else 0, ?_⟩
    funext
    simp [g, ite_smul, H, holonomy_apply, regularPathFn, Function.comp_def]
  obtain ⟨c, h⟩ := this
  exact ⟨c, fun γ => congrFun h.symm γ⟩

end
end OAI.NumberTheory.Transcendence.Curves
