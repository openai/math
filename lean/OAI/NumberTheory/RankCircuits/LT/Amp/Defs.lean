module

public import Mathlib.Topology.Instances.Complex
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

namespace Amp
variable {X : Type*} [TopologicalSpace X] {s t : Set X} {f g : X → ℂ}

structure Estimate (T : (X → ℂ) → ℂ) (C : ℝ) (s : Set X) : Prop where
  nonneg : 0 ≤ C
  le : ∀ {f : X → ℂ}, Continuous f → ∀ {r : ℝ}, 0 ≤ r →
    (∀ x ∈ s, ‖f x‖ ≤ r) → ‖T f‖ ≤ C*r

structure Admissible (T : (X → ℂ) → ℂ) : Prop where
  add : ∀ {f g : X → ℂ}, Continuous f → Continuous g →
    T (fun x => f x + g x) = T f + T g
  left : ∀ (c : ℂ) {f : X → ℂ}, Continuous f → T (fun x => c * f x) = c * T f
  bounded : ∃ C s, IsCompact s ∧ Estimate T C s

variable {T U : (X → ℂ) → ℂ} {C C' : ℝ}

lemma Estimate.mono (h : Estimate T C s) (hC : C ≤ C') (hs : s ⊆ t) : Estimate T C' t :=
  ⟨h.nonneg.trans hC, fun hf _ hr hf' => (h.le hf hr (fun x hx => hf' x (hs hx))).trans
    (mul_le_mul_of_nonneg_right hC hr)⟩

lemma Estimate.add (h : Estimate T C s) (h' : Estimate U C' s) :
    Estimate (T + U) (C + C') s := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, ?_⟩
  intro f hf r hr hf'
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.le hf hr hf') (h'.le hf hr hf'))

lemma Estimate.smul (h : Estimate T C s) (c : ℂ) : Estimate (c • T) (‖c‖*C) s := by
  refine ⟨mul_nonneg (norm_nonneg c) h.nonneg, ?_⟩
  intro f hf r hr hf'
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.le hf hr hf') (norm_nonneg c)

def space (X : Type*) [TopologicalSpace X] : Submodule ℂ ((X → ℂ) → ℂ) where
  carrier := {T | Admissible T ∧ ∀ f, ¬Continuous f → T f = 0}
  zero_mem' := by
    refine ⟨⟨?_, ?_, 0, ∅, isCompact_empty, le_rfl, ?_⟩, fun _ _ => rfl⟩ <;> simp
  add_mem' := by
    rintro T U ⟨h,h0⟩ ⟨h',h0'⟩
    obtain ⟨C,s,hs,H⟩ := h.bounded
    obtain ⟨C',t,ht,H'⟩ := h'.bounded
    refine ⟨⟨?_, ?_, _, _, hs.union ht,
      (H.mono le_rfl Set.subset_union_left).add (H'.mono le_rfl Set.subset_union_right)⟩, ?_⟩
    · intro f g hf hg
      rw [Pi.add_apply,h.add hf hg,h'.add hf hg,Pi.add_apply,Pi.add_apply,add_add_add_comm]
    · intro c f hf
      rw [Pi.add_apply,h.left c hf,h'.left c hf,Pi.add_apply,mul_add]
    · intro f hf
      rw [Pi.add_apply,h0 f hf,h0' f hf,add_zero]
  smul_mem' := by
    rintro c T ⟨h,h0⟩
    obtain ⟨C,s,hs,H⟩ := h.bounded
    refine ⟨⟨?_, ?_, _, _, hs, H.smul c⟩, ?_⟩
    · intro f g hf hg
      rw [Pi.smul_apply,h.add hf hg,smul_add]; rfl
    · intro d f hf
      rw [Pi.smul_apply,h.left d hf,smul_eq_mul,mul_left_comm]; rfl
    · intro f hf
      rw [Pi.smul_apply,h0 f hf,smul_zero]

end Amp

/-- Complex-linear functionals on continuous functions subject to a uniform
bound on some compact. Evaluated as zero on discontinuous functions. -/
def Amp (X : Type*) [TopologicalSpace X] : Type _ := Amp.space X

namespace Amp

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

instance addCommGroup : AddCommGroup (Amp X) := inferInstanceAs (AddCommGroup (space X))
instance module : Module ℂ (Amp X) := inferInstanceAs (Module ℂ (space X))

def run (A : Amp X) : (X → ℂ) → ℂ := A.1
instance : CoeFun (Amp X) (fun _ => (X → ℂ) → ℂ) := ⟨run⟩

lemma admissible (A : Amp X) : Admissible A := A.2.1
lemma apply_of_not_continuous (A : Amp X) (hf : ¬Continuous f) : A f = 0 := A.2.2 _ hf

@[ext] lemma ext (h : ∀ f : X → ℂ, Continuous f → A f = B f) : A = B := by
  apply Subtype.ext
  funext f
  change A f = B f
  by_cases hf : Continuous f
  · exact h f hf
  rw [A.apply_of_not_continuous hf,B.apply_of_not_continuous hf]

@[simp] lemma zero_apply (f : X → ℂ) : (0 : Amp X) f = 0 := rfl
@[simp] lemma add_apply (A B : Amp X) (f : X → ℂ) : (A+B) f = A f+B f := rfl
@[simp] lemma neg_apply (A : Amp X) (f : X → ℂ) : (-A) f = -A f := rfl
@[simp] lemma sub_apply (A B : Amp X) (f : X → ℂ) : (A-B) f = A f-B f := rfl
@[simp] lemma smul_apply (c : ℂ) (A : Amp X) (f : X → ℂ) : (c • A) f = c*A f := rfl

def atTest (f : X → ℂ) : Amp X →ₗ[ℂ] ℂ where
  toFun A := A f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sum_apply {ι : Type*} (u : Finset ι) (F : ι → Amp X) (f : X → ℂ) :
    (∑ i ∈ u, F i) f = ∑ i ∈ u, F i f :=
  map_sum (atTest f) F u

section
variable (A : Amp X)

lemma eval_add (hf : Continuous f) (hg : Continuous g) :
    A (fun x => f x + g x) = A f + A g :=
  A.admissible.add hf hg

lemma eval_left (c : ℂ) (hf : Continuous f) :
    A (fun x => c * f x) = c * A f :=
  A.admissible.left c hf

lemma eval_right (c : ℂ) (hf : Continuous f) :
    A (fun x => f x * c) = A f * c := by
  simpa only [mul_comm c] using A.eval_left c hf

@[simp] lemma eval_zero : A (fun _ => 0) = 0 := by
  simpa using A.eval_left 0 (continuous_const (y := 1))

lemma eval_neg (hf : Continuous f) : A (fun x => -f x) = -A f := by
  simpa using A.eval_left (-1) hf

lemma eval_sub (hf : Continuous f) (hg : Continuous g) :
    A (fun x => f x - g x) = A f - A g := by
  simpa only [sub_eq_add_neg,A.eval_neg hg] using A.eval_add hf (show Continuous (fun x => -g x) from hg.neg)

lemma eval_sum {ι : Type*} (u : Finset ι) {F : ι → X → ℂ}
    (h : ∀ i ∈ u, Continuous (F i)) :
    A (fun x => ∑ i ∈ u, F i x) = ∑ i ∈ u, A (F i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    rw [eval_add A h.1 (by exact continuous_finsetSum _ h.2), ih h.2]

end

def Within (A : Amp X) (s : Set X) : Prop :=
  ∀ ⦃f g : X → ℂ⦄, Continuous f → Continuous g → Set.EqOn f g s → A f = A g

def Bound (A : Amp X) (C : ℝ) (s : Set X) : Prop :=
  Estimate A C s

lemma bounded (A : Amp X) : ∃ C s, IsCompact s ∧ A.Bound C s := A.admissible.bounded

lemma Bound.mono (h : A.Bound C s) (hC : C ≤ C') (hs : s ⊆ t) : A.Bound C' t :=
  Estimate.mono h hC hs

lemma Bound.add (h : A.Bound C s) (h' : B.Bound C' s) : (A+B).Bound (C+C') s :=
  Estimate.add h h'

lemma Bound.smul (h : A.Bound C s) (c : ℂ) : (c • A).Bound (‖c‖*C) s :=
  Estimate.smul h c

lemma Bound.neg (h : A.Bound C s) : (-A).Bound C s := by simpa using h.smul (-1)
lemma Bound.sub (h : A.Bound C s) (h' : B.Bound C' s) : (A-B).Bound (C+C') s := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma bound_zero (s : Set X) : (0 : Amp X).Bound 0 s := by
  constructor
  · exact le_rfl
  simp

lemma Bound.dist (h : A.Bound C s) (hf : Continuous f) (hg : Continuous g)
    {r : ℝ} (hr : 0 ≤ r) (hfg : ∀ x ∈ s, dist (f x) (g x) ≤ r) :
    dist (A f) (A g) ≤ C*r := by
  rw [dist_eq_norm_sub, ← eval_sub _ hf hg]
  exact h.le (hf.sub hg) hr (fun x hx => by simpa [dist_eq_norm_sub] using hfg x hx)

lemma Bound.within (h : A.Bound C s) : A.Within s := by
  intro f g hf hg e
  simpa using h.dist hf hg (r := 0) le_rfl (fun x hx => by simp [e hx])

lemma exists_within (A : Amp X) : ∃ s, IsCompact s ∧ A.Within s := by
  obtain ⟨_,s,h,H⟩ := A.bounded
  exact ⟨s,h,H.within⟩

lemma Within.mono (h : A.Within s) (hs : s ⊆ t) : A.Within t :=
  fun _ _ hf hg e => h hf hg (e.mono hs)

lemma within_zero (s : Set X) : (0 : Amp X).Within s := (bound_zero s).within

lemma within_univ (A : Amp X) : A.Within Set.univ :=
  fun _ _ _ _ e => congrArg _ (funext fun x => e (Set.mem_univ x))

lemma Within.add (h : A.Within s) (h' : B.Within s) : (A+B).Within s := by
  intro f g hf hg e; rw [add_apply,add_apply,h hf hg e,h' hf hg e]

lemma Within.smul (h : A.Within s) (c : ℂ) : (c • A).Within s := by
  intro f g hf hg e; rw [smul_apply,smul_apply,h hf hg e]

lemma Within.neg (h : A.Within s) : (-A).Within s := by simpa using h.smul (-1)
lemma Within.sub (h : A.Within s) (h' : B.Within s) : (A-B).Within s := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma within_iff_zero : A.Within s ↔
    ∀ ⦃f : X → ℂ⦄, Continuous f → (∀ x ∈ s, f x = 0) → A f = 0 := by
  constructor
  · intro h f hf e; exact (h hf continuous_const (fun x hx => e x hx)).trans A.eval_zero
  intro h f g hf hg e
  rw [← sub_eq_zero, ← eval_sub _ hf hg]
  exact h (hf.sub hg) (fun x hx => sub_eq_zero.mpr (e hx))

variable {T : (X → ℂ) → ℂ}

open Classical in
def build (T : (X → ℂ) → ℂ) (h : Admissible T) : Amp X := by
  refine ⟨fun f => if Continuous f then T f else 0, ⟨?_,?_,?_⟩, fun _ h => ite_eq_right h⟩
  · intro f g hf hg
    rw [ite_eq_left (by fun_prop),ite_eq_left hf,ite_eq_left hg,h.add hf hg]
  · intro c f hf
    rw [ite_eq_left (by fun_prop),ite_eq_left hf,h.left c hf]
  · obtain ⟨C,s,h,H⟩ := h.bounded
    refine ⟨C,s,h,H.nonneg,?_⟩
    intro f hf r hr he
    rw [ite_eq_left hf]; exact H.le hf hr he

lemma build_apply (h : Admissible T) (hf : Continuous f) : build T h f = T f := by
  classical
  exact ite_eq_left hf

def point (x : X) : Amp X :=
  build (fun f => f x) (by
    refine ⟨?_, ?_, 1, {x}, isCompact_singleton, zero_le_one, ?_⟩
    · intros; rfl
    · intros; rfl
    intro f _ _ _ b; simpa using b x rfl)

lemma point_apply (x : X) (hf : Continuous f) : point x f = f x := by
  rw [point,build_apply _ hf]

lemma bound_point (x : X) : (point x).Bound 1 {x} := by
  refine ⟨zero_le_one,?_⟩
  intro f hf _ _ b; rw [point_apply _ hf, one_mul]; exact b x rfl

lemma within_point (x : X) : (point x).Within {x} := (bound_point x).within

end Amp

end OAI.NumberTheory.RankCircuits.LT
