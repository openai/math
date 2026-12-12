module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Tensor
public import Mathlib.Algebra.Lie.OfAssociative
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Shuffle
import OAI.NumberTheory.Transcendence.MixedTate.EDS.Regularize

/-!
# Lie polynomials, support gradings, and primitivity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open Curves

variable {k l α β : Type*} [CommRing k] [CommRing l]
instance : LieRing (T k α) := LieRing.ofAssociativeRing

variable {P Q : T k α}

/-- Span of iterated brackets of letters. log-free/direct-sum
(not completed), ordinary Lie (not restricted). -/
inductive IsLie : T k α → Prop
  | zero : IsLie 0
  | letter (a : α) : IsLie (X k a)
  | add {P Q : _} : IsLie P → IsLie Q → IsLie (P+Q)
  | smul (c : k) {P : _} : IsLie P → IsLie (c • P)
  | ad (a : α) {P : _} : IsLie P → IsLie ⁅X k a, P⁆

lemma IsLie.neg (h : IsLie P) : IsLie (-P) := by simpa using h.smul (-1)

lemma IsLie.sub (h : IsLie P) (g : IsLie Q) : IsLie (P-Q) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma IsLie.bracket (h : IsLie P) (g : IsLie Q) : IsLie ⁅P,Q⁆ := by
  induction h generalizing Q with
  | zero => rw [zero_lie]; exact .zero
  | letter => exact g.ad _
  | add _ _ i j => rw [add_lie]; exact (i g).add (j g)
  | smul _ _ i => rw [smul_lie]; exact (i g).smul _
  | ad _ _ i => rw [lie_lie]; exact ((i g).ad _).sub (i (g.ad _))

lemma map_bracket {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (x y : R) : f ⁅x,y⁆ = ⁅f x, f y⁆ := by simp [Ring.lie_def]

lemma IsLie.map (h : IsLie P) (f : T k α →ₐ[k] T k β) (hx : ∀ a, IsLie (f (X k a))) :
    IsLie (f P) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | letter => exact hx _
  | add _ _ i j => rw [map_add]; exact i.add j
  | smul _ _ i => rw [map_smul]; exact i.smul _
  | ad _ _ i => rw [map_bracket]; exact (hx _).bracket i

lemma IsLie.change_base (h : IsLie P) (f : k →+* l) : IsLie (base f P) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | letter => rw [base_X]; exact .letter _
  | add _ _ i j => rw [map_add]; exact i.add j
  | smul _ _ i => rw [base_smul]; exact i.smul _
  | ad _ _ i => rw [map_bracket, base_X]; exact i.ad _

lemma IsLie.lift (h : IsLie P) (f : l →+* k) (hf : Function.Surjective f) :
    ∃ Q, IsLie Q ∧ base f Q = P := by
  induction h with
  | zero => exact ⟨0, .zero, map_zero _⟩
  | letter a => exact ⟨_, .letter a, base_X ..⟩
  | add _ _ i j =>
    obtain ⟨_, h, rfl⟩ := i
    obtain ⟨_, g, rfl⟩ := j
    exact ⟨_, h.add g, map_add ..⟩
  | smul c _ i =>
    obtain ⟨_, h, rfl⟩ := i
    obtain ⟨t,rfl⟩ := hf c
    exact ⟨_, h.smul t, base_smul ..⟩
  | ad a _ i =>
    obtain ⟨_, h, rfl⟩ := i
    exact ⟨_, h.ad a, by rw [map_bracket, base_X]⟩

lemma bracket_smul (c : k) (P Q : T k α) : ⁅P,c • Q⁆ = c • ⁅P,Q⁆ := lie_smul c P Q

lemma part_ad (p : List α → Prop) (hp : ∀ u v : List α, u.Perm v → (p u ↔ p v))
    (a : α) (P : T k α) :
    part p ⁅X k a, P⁆ = ⁅X k a, part (fun w => p (a::w)) P⁆ := by
  classical
  induction P using induct with
  | word w =>
    rw [Ring.lie_def, map_sub, ← W_cons, X, ← W_append, part_W, part_W, part_W]
    simp only [hp (w ++ [a]) (a::w) List.perm_append_comm]
    split
    · rw [W_append, W_cons]; rfl
    · simp
  | smul _ _ i => rw [bracket_smul, map_smul, map_smul, i, bracket_smul]
  | _ => simp [*]

lemma IsLie.project (h : IsLie P) (p : List α → Prop)
    (hp : ∀ u v : List α, u.Perm v → (p u ↔ p v)) :
    IsLie (part p P) := by
  classical
  induction h generalizing p with
  | zero => rw [map_zero]; exact .zero
  | letter =>
    rw [X, part_W]
    split
    · exact .letter _
    · exact .zero
  | add _ _ i j => rw [map_add]; exact (i p hp).add (j p hp)
  | smul _ _ i => rw [map_smul]; exact (i p hp).smul _
  | ad _ _ i =>
    rw [part_ad p hp]
    exact (i _ (fun _ _ h => hp _ _ (h.cons _))).ad _

@[simp] lemma coeff_mul_nil (P Q : T k α) : (P*Q) [] = P [] * Q [] := by
  induction P using induct_left with
  | letter => rw [mul_assoc]; simp
  | _ => simp [*, add_mul, mul_assoc]

lemma IsLie.nil (h : IsLie P) : P [] = 0 := by
  classical
  induction h <;> simp [*, Ring.lie_def]

/-! ## Tests by lists of linear forms -/

section test
variable (f : β → α → k)

/-- Pointwise letter pairing if lengths match. -/
def pair : List β → List α → k
  | [], [] => 1
  | b::v, a::w => f b a * pair v w
  | _, _ => 0

lemma pair_zero (v w) (h : v.length ≠ w.length) : pair f v w = 0 := by
  induction v generalizing w with
  | nil => cases w <;> simp_all [pair]
  | cons b v ih =>
    cases w <;> simp_all [pair]

lemma pair_last (v w b a) :
    pair f (v ++ [b]) (w ++ [a]) = f b a * pair f v w := by
  induction v generalizing w with
  | nil => cases w <;> simp [pair]
  | cons c v ih =>
    cases w with
    | nil => rw [pair_zero]; simp [pair]; simp
    | cons => simp [pair, ih, mul_left_comm]

def test (v : List β) : T k α →ₗ[k] k :=
  lift (pair f v)

@[simp] lemma test_W (v w) : test f v (W k w) = pair f v w :=
  lift_W _ _

lemma test_on (v) (h : On (fun w => v.length ≠ w.length) P) : test f v P = 0 := by
  induction h using On.induct with
  | word w hw => rw [test_W, pair_zero _ _ _ hw]
  | _ => simp [*]

@[simp] lemma test_empty (P : T k α) : test f [] P = P [] := by
  classical
  induction P using induct with
  | word w => cases w <;> simp [pair]
  | _ => simp [*]

@[simp] lemma test_one (v) : test f v 1 = if v = [] then 1 else 0 := by
  cases v <;> rw [← W_nil, test_W] <;> simp [pair]

@[simp] lemma test_left (b v a) (P : T k α) :
    test f (b::v) (X k a * P) = f b a * test f v P := by
  induction P using induct with
  | word => rw [← W_cons, test_W, pair, test_W]
  | _ => simp [*, mul_add, mul_left_comm]

@[simp] lemma test_right (b v a) (P : T k α) :
    test f (v ++ [b]) (P * X k a) = f b a * test f v P := by
  induction P using induct with
  | word => rw [X, ← W_append, test_W, pair_last, test_W]
  | _ => simp [*, add_mul, mul_add, mul_left_comm]

lemma test_delta [DecidableEq α] (w) (P : T k α) :
    test (fun b a => if a = b then 1 else 0) w P = P w := by
  induction P using induct_left generalizing w with
  | letter => cases w <;> simp [*]
  | _ => simp [*]

def cross (u v : List β) : T k α →ₗ[k] k :=
  shuffleSum (test f) u v

lemma cross_apply (u v) (P : T k α) :
    cross f u v P = shuffleSum (fun w => test f w P) u v :=
  map_shuffleSum (LinearMap.applyₗ (R := k) P) _ _ _

lemma cross_X_left (a : α) {u v} (hu : u ≠ []) (hv : v ≠ [])
    (h : ∀ u v, u ≠ [] → v ≠ [] → cross f u v P = 0) :
    cross f u v (X k a * P) =
      test f u (X k a) * test f v P + test f v (X k a) * test f u P := by
  obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨c,v,rfl⟩ := List.exists_cons_of_ne_nil hv
  have tx d w : test f (d::w) (X k a) = f d a * (if w = [] then 1 else 0) := by
    simpa using test_left f d w a (1 : T k α)
  rw [cross_apply, shuffleSum_cons_cons]
  simp only [test_left, shuffleSum_mul_left, ← cross_apply, tx]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases e : u = []
    · simp [e, cross]
    · simp [e, h _ _ e hv]
  · by_cases e : v = []
    · simp [e, cross]
    · simp [e, h _ _ hu e]

lemma cross_X_right (a : α) {u v} (hu : u ≠ []) (hv : v ≠ [])
    (h : ∀ u v, u ≠ [] → v ≠ [] → cross f u v P = 0) :
    cross f u v (P * X k a) =
      test f u (X k a) * test f v P + test f v (X k a) * test f u P := by
  have split (w : List β) (h : w ≠ []) : ∃ b v, w = v ++ [b] := by
    cases w using List.reverseRecOn with
    | nil => contradiction
    | append_singleton => exact ⟨_, _, rfl⟩
  obtain ⟨b,u,rfl⟩ := split _ hu
  obtain ⟨c,v,rfl⟩ := split _ hv
  have tx d w : test f (w ++ [d]) (X k a) = f d a * (if w = [] then 1 else 0) := by
    simpa using test_right f d w a (1 : T k α)
  rw [cross_apply, shuffleSum_last]
  simp only [test_right, shuffleSum_mul_left, ← cross_apply, tx]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases e : u = []
    · simp [e, cross]
    · simp [e, h _ _ e hv]
  · by_cases e : v = []
    · simp [e, cross]
    · simp [e, h _ _ hu e]

lemma IsLie.cross_zero (h : IsLie P) (u v) (hu : u ≠ []) (hv : v ≠ []) : cross f u v P = 0 := by
  induction h generalizing u v with
  | zero => simp
  | letter a =>
    rw [cross_apply]
    refine Eq.trans (shuffleSum_congr ?_) (shuffleSum_zero u v)
    intro w hw
    rw [X, test_W]
    apply pair_zero
    have := length_of_mem_shuffles hw
    have := List.length_pos_iff.2 hu
    have := List.length_pos_iff.2 hv
    simp; omega
  | add _ _ i j => rw [map_add, i _ _ hu hv, j _ _ hu hv, add_zero]
  | smul _ _ i => rw [map_smul, i _ _ hu hv, smul_zero]
  | ad a _ i =>
    rw [Ring.lie_def, map_sub, cross_X_left f a hu hv i, cross_X_right f a hu hv i, sub_self]

lemma IsLie.shuffle_test (h : IsLie P) {u v} (hu : u ≠ []) (hv : v ≠ []) :
    shuffleSum (fun w => test f w P) u v = 0 := by
  rw [← cross_apply]
  exact h.cross_zero f _ _ hu hv

end test

/-- Vanishing on shuffle products of nonempty words (agnostic about
constant coefficient, since it's convenient). -/
def Prim (P : T k α) :=
  ∀ u v, u ≠ [] → v ≠ [] → shuffleSum P u v = 0

lemma IsLie.prim (h : IsLie P) : Prim P := by
  classical
  intro u v hu hv
  simpa only [test_delta] using h.shuffle_test (fun b a => if a = b then 1 else 0) hu hv

lemma Prim.add (h : Prim P) (g : Prim Q) : Prim (P+Q) := by
  intro u v hu hv
  change shuffleSum (fun w => P w + Q w) _ _ = _
  rw [shuffleSum_add, h u v hu hv, g u v hu hv, add_zero]

lemma Prim.smul (h : Prim P) (c : k) : Prim (c • P) := by
  intro u v hu hv
  change shuffleSum (fun w => c * P w) _ _ = _
  rw [shuffleSum_mul_left, h u v hu hv, mul_zero]

lemma Prim.sub (h : Prim P) (g : Prim Q) : Prim (P-Q) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

lemma Prim.omit_letter (h : Prim P) {a} (ha : ∀ v, P (a::v) = 0) :
    On (fun w => a ∉ w) P := by
  have aux (f : List α → k) (hf : ∀ u v, shuffleSum f u (a::v) = 0)
      (u v) : f (u ++ a::v) = 0 := by
    induction u generalizing f with
    | nil => simpa using hf [] v
    | cons b u ih =>
      have hz : (fun w => f (a::w)) = (fun _ => 0) := by funext w; simpa using hf [] w
      refine ih (fun w => f (b::w)) (fun u v => ?_)
      have h' := hf (b::u) v
      rwa [shuffleSum_cons_cons, hz, shuffleSum_zero, add_zero] at h'
  intro w hw hmem
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hmem
  apply hw
  apply aux
  rintro (_|_) v
  · simp [ha]
  · exact h _ _ (by simp) (by simp)

lemma coeff_ad_replicate (a b : α) (P : T k α) (n : ℕ) :
    ⁅X k a,P⁆ (List.replicate n b) = 0 := by
  classical
  rw [Ring.lie_def, coeff_sub, sub_eq_zero]
  cases n with
  | zero => simp
  | succ n =>
    rw [← test_delta, ← test_delta]
    nth_rw 1 [List.replicate_succ]
    rw [test_left, List.replicate_succ', test_right]

lemma IsLie.replicate (h : IsLie P) (a : α) {n : ℕ} (hn : n ≠ 1) :
    P (List.replicate n a) = 0 := by
  classical
  induction h with
  | ad => exact coeff_ad_replicate ..
  | letter b =>
    rw [coeff_X, ite_eq_right]
    intro e; exact hn (by simpa using congrArg List.length e.symm)
  | _ => simp [*]

section shift
variable [DecidableEq α]

def shift (a : α) : T k α →ₐ[k] T k α :=
  subLetters fun b => X k b + if b = a then 1 else 0

@[simp] lemma shift_X (a b : α) :
    shift a (X k b) = X k b + if b = a then 1 else 0 :=
  subLetters_X _ _

omit [DecidableEq α] in
lemma bracket_add_const (P Q : T k α) (c : k) :
    ⁅P, Q + c • 1⁆ = ⁅P,Q⁆ := by
  rw [lie_add, bracket_smul]
  simp [Ring.lie_def]

lemma shift_ad (a b : α) (P : T k α) : shift a ⁅X k b,P⁆ = ⁅X k b, shift a P⁆ := by
  rw [map_bracket, shift_X]
  split
  · rw [add_lie]; simp [Ring.lie_def]
  · rw [add_zero]

lemma IsLie.shift_eq (h : IsLie P) (a : α) : shift a P = P + P [a] • 1 := by
  induction h with
  | zero => simp
  | letter b => by_cases e : b = a <;> simp [e]
  | add _ _ i j => rw [map_add, i, j, coeff_add, add_smul]; ac_rfl
  | smul _ _ i => rw [map_smul, i, coeff_smul, smul_add, mul_smul]
  | ad b _ i =>
    rw [shift_ad, i, bracket_add_const, ← List.replicate_one,
      coeff_ad_replicate, zero_smul, add_zero]

lemma IsLie.fixed (h : IsLie P) {a : α} (ha : P [a] = 0) : shift a P = P := by
  rw [h.shift_eq, ha, zero_smul, add_zero]

end shift

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
