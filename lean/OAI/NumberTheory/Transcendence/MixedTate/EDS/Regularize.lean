module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Defs
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Regularization via deleting an endpoint letter
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Curves

variable {K : Type*} [Field K]

/-- A positive grading for a slice calculation. -/
structure Slice {S R : Type*} [CommRing S] [CommRing R] [Algebra K S] [Algebra K R]
    (ι : S →ₐ[K] R) (x : R) (G : ℕ → Submodule K R) where
  inj : Function.Injective ι
  D : R →ₗ[K] R
  const (c) : D (ι c) = 0
  ker (P) : D P = 0 → ∃ c, ι c = P
  step (P) : D (P * x) = D P * x + P
  span (W : Submodule K R) : (∀ n, G n ≤ W) → ∀ P : R, P ∈ W
  init : G 0 ≤ D.ker
  prev (n) : G (n+1) ≤ (G n).comap D
  next (n) : G n ≤ (G (n+1)).comap (LinearMap.mulRight K x)

namespace Slice

variable [CharZero K] {S R : Type*} [CommRing S] [CommRing R] [Algebra K S] [Algebra K R]
  {ι : S →ₐ[K] R} {x : R} {G : ℕ → Submodule K R} (s : Slice ι x G)

open Polynomial

include s

omit [CharZero K] in
lemma eval_derivative (p : S[X]) :
    aevalTower ι x (derivative p) = s.D (aevalTower ι x p) := by
  induction p using Polynomial.induction_on with
  | C => simp [s.const]
  | add => simp [*]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one]
    rw [map_add, map_mul, ih, map_mul _ _ X, aevalTower_X, s.step]

lemma injective : Function.Injective (aevalTower ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun p h => ?_
  obtain ⟨n, hn⟩ : ∃ n, derivative^[n] p = 0 :=
    ⟨_, iterate_derivative_eq_zero (Nat.lt_succ_self _)⟩
  have : IsAddTorsionFree S := .of_isTorsionFree K S
  induction n generalizing p with
  | zero => exact hn
  | succ n ih =>
    have : derivative p = 0 := ih _ (by rw [s.eval_derivative, h, map_zero]) hn
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_derivative_eq_zero this⟩
    have : c = 0 := s.inj (by rw [map_zero, ← aevalTower_C ι x, h])
    rw [this, map_zero]

omit [CharZero K] in
lemma D_pow (c : S) (i : ℕ) :
    s.D (ι c * x^(i+1)) = (↑(i+1 : ℕ) : K) • (ι c * x^i) := by
  induction i with
  | zero => simp [s.step, s.const]
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, s.step, ih, smul_mul_assoc, mul_assoc, ← pow_succ,
      Nat.cast_add (i+1), Nat.cast_one, add_smul, one_smul]

lemma grade_span (n : ℕ) (W : Submodule K R)
    (h : ∀ c i, ι c * x^i ∈ G n → ι c * x^i ∈ W) :
    G n ≤ W := by
  induction n generalizing W with
  | zero =>
    intro P hP
    obtain ⟨c, rfl⟩ := s.ker P (s.init hP)
    simpa using h c 0 (by simpa)
  | succ n ih =>
    have hint : G n ≤ (W ⊓ G (n+1)).map s.D := by
      refine ih _ fun c i hi => ?_
      have hi' : ι c * x^(i+1) ∈ G (n+1) := by
        rw [pow_succ, ← mul_assoc]; exact s.next _ hi
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := K).mpr (Nat.succ_ne_zero i))).1
        ⟨_, ⟨h _ _ hi', hi'⟩, s.D_pow ..⟩
    intro P hP
    obtain ⟨Q, ⟨hQ, hQ'⟩, e⟩ := hint (show s.D P ∈ G n from s.prev n hP)
    obtain ⟨c, hc⟩ := s.ker (P-Q) (by rw [map_sub, e, sub_self])
    have hdiff := h c 0 (by simpa [hc] using sub_mem hP hQ')
    rw [pow_zero, mul_one, hc] at hdiff
    simpa using add_mem hdiff hQ

lemma surjective : Function.Surjective (aevalTower ι x) := by
  apply s.span (aevalTower ι x).range.toSubmodule
  exact fun n => s.grade_span n _ fun c i _ => ⟨C c * X^i, by simp⟩

def equiv : S[X] ≃ₐ[K] R :=
  AlgEquiv.ofBijective _ ⟨s.injective, s.surjective⟩

lemma equiv_X : s.equiv X = x := aevalTower_X ..
lemma equiv_C (c) : s.equiv (C c) = ι c := aevalTower_C ..

def proj : R →ₐ[K] S :=
  (aevalTower (AlgHom.id K S) 0).comp s.equiv.symm.toAlgHom

lemma proj_x : s.proj x = 0 := by
  rw [← congrArg s.proj s.equiv_X]
  simp [proj]

lemma proj_const (c) : s.proj (ι c) = c := by
  rw [← s.equiv_C]
  simp [proj]

lemma proj_grade {n P} (h : P ∈ G n) : ι (s.proj P) ∈ G n := by
  refine s.grade_span n ((G n).comap (ι.comp s.proj).toLinearMap) ?_ h
  intro c i hi
  change ι (s.proj _) ∈ G n
  rw [map_mul, s.proj_const, map_pow, s.proj_x]
  cases i with
  | zero => simpa using hi
  | succ => simp

lemma ext {T : Type*} [CommRing T] [Algebra K T] {f g : R →ₐ[K] T} (hx : f x = g x)
    (hc : ∀ c, f (ι c) = g (ι c)) : f = g := by
  refine AlgHom.ext <| s.span (f.equalizer g).toSubmodule ?_
  exact fun n => s.grade_span n _ fun c i _ => show f _ = g _ by simp [hx, hc]

end Slice

variable (K)

/-- Homogeneous piece for length. -/
def grade (n : ℕ) := supported K (fun w => w.length = n)

lemma grade_word (w) : word K w ∈ grade K w.length := word_mem rfl

variable {K}

lemma grade_mul {n m} {P Q : H K} (h : P ∈ grade K n) (h' : Q ∈ grade K m) :
    P * Q ∈ grade K (n+m) := by
  refine supported_mul h h' _ ?_
  rintro u v rfl rfl w hw
  exact word_mem (length_of_mem_shuffles hw)

lemma supported_both {p q} {P : H K} (hp : P ∈ supported K p) (hq : P ∈ supported K q) :
    P ∈ supported K (fun w => p w ∧ q w) := by
  classical
  let proj := H.lift (K := K) fun w => if p w then word K w else 0
  have h : proj P = P := by
    refine supported_le (proj.eqLocus LinearMap.id) ?_ hp
    intro w hw
    change proj _ = word K w
    simp [proj, hw]
  rw [← h]
  refine supported_le ((supported K fun w => p w ∧ q w).comap proj) ?_ hq
  intro w hw
  simp only [Submodule.mem_comap, proj, H.lift_word]
  split
  · exact word_mem ⟨by assumption, hw⟩
  · exact zero_mem _

lemma grade_Z_le (n : ℕ) (U : Submodule K (H0 K))
    (h : ∀ i : Index, (spell i.val).length = n → Z K i ∈ U) :
    (grade K n).comap (H0 K).val.toLinearMap ≤ U := by
  intro P hP
  change P.val ∈ grade K n at hP
  have : P.val ∈ U.map (H0 K).val.toLinearMap := by
    refine supported_le _ ?_ (supported_both (p := Admissible) P.property hP)
    rintro w ⟨hw, he⟩
    obtain ⟨i,rfl⟩ : ∃ i, spell i = w := ⟨_, spell_parse hw.1⟩
    exact ⟨_, h ⟨i, (admissible_spell _).1 hw⟩ he, rfl⟩
  obtain ⟨Q, hQ, e⟩ := this
  exact Subtype.ext e ▸ hQ

lemma shuffleSum_last {α M : Type*} [AddCommMonoid M] (f : List α → M)
    (u v : List α) (a b : α) :
    shuffleSum f (u ++ [a]) (v ++ [b]) =
      shuffleSum (fun w => f (w ++ [a])) u (v ++ [b]) +
      shuffleSum (fun w => f (w ++ [b])) (u ++ [a]) v := by
  induction u generalizing f v with
  | nil =>
    induction v generalizing f with
    | nil => simp [shuffleSum_cons_cons, add_comm]
    | cons d v ih =>
      simp only [List.nil_append] at *
      simp only [List.cons_append, shuffleSum_cons_cons, ih, shuffleSum_nil_left]
      ac_rfl
  | cons c u hu =>
    induction v generalizing f with
    | nil =>
      have h := hu (fun w => f (c :: w)) []
      simp only [List.nil_append] at *
      simp only [List.cons_append, shuffleSum_cons_cons, h, shuffleSum_nil_right]
      ac_rfl
    | cons d v hv =>
      have h := hu (fun w => f (c :: w)) (d :: v)
      simp only [List.cons_append] at *
      simp only [shuffleSum_cons_cons, h, hv, List.cons_append]
      ac_rfl

variable (K)

def dx : H K →ₗ[K] H K :=
  H.lift fun w => if w.getLast? = some false then word K w.dropLast else 0

@[simp] lemma dx_nil : dx K (word K []) = 0 := by simp [dx]

@[simp] lemma dx_last (w) (a) :
    dx K (word K (w ++ [a])) = if a = false then word K w else 0 := by simp [dx]

lemma dx_ker (P : H K) (h : dx K P = 0) : P ∈ H1 K := by
  let back := H.lift (K := K) fun w => word K (w ++ [false])
  have : P - back (dx K P) ∈ H1 K := by
    clear h
    induction P using H.induction_word with
    | zero => simp
    | add _ _ h g => rw [map_add, map_add, add_sub_add_comm]; exact add_mem h g
    | smul _ _ h => rw [map_smul, map_smul, ← smul_sub]; exact (H1 K).smul_mem h _
    | word w =>
      cases w using List.reverseRecOn with
      | nil => simp; exact one_mem _
      | append_singleton w a =>
        cases a
        · simp [back]
        · simp; exact word_mem (by simp [EndY] : EndY _)
  simpa [h] using this

def xSlice : Slice (H1 K).val (word K [false]) (grade K) where
  inj := Subtype.val_injective
  D := dx K
  ker P h := ⟨⟨P, dx_ker K P h⟩, rfl⟩
  const c := by
    refine supported_le (dx K).ker ?_ (show c.val ∈ supported K EndY from c.prop)
    intro w hw
    unfold EndY at hw
    simp [dx, hw]
  step P := by
    induction P using H.induction_word with
    | zero => simp
    | add => simp only [add_mul, map_add, *]; ac_rfl
    | smul => simp [*, smul_add]
    | word w =>
      rw [H.word_mul, map_shuffleSum]
      cases w using List.reverseRecOn with
      | nil => simp [dx]
      | append_singleton w a =>
        rw [← List.nil_append [false], shuffleSum_last _ w [] _ false]
        cases a <;> simp [H.word_mul]
  span W h P := by
    induction P using H.induction_word with
    | zero => exact zero_mem _
    | add _ _ h g => exact add_mem h g
    | smul _ _ h => exact W.smul_mem _ h
    | word w => exact h _ (grade_word K w)
  init := supported_le _ (by simp)
  prev n := by
    refine supported_le _ fun w h => ?_
    simp only [Submodule.mem_comap, dx, H.lift_word]
    split
    · exact word_mem (by simp [h])
    · exact zero_mem _
  next _ _ h := grade_mul h (grade_word K [false])

def dy : H K →ₗ[K] H K :=
  H.lift fun w => if w.head? = some true then word K w.tail else 0

lemma dy_step (P : H K) : dy K (P * word K [true]) =
    dy K P * word K [true] + P := by
  induction P using H.induction_word with
  | zero => simp
  | add => simp only [add_mul, map_add, *]; ac_rfl
  | smul => simp [*, smul_add]
  | word w =>
    rw [H.word_mul, map_shuffleSum]
    rcases w with _ | ⟨(_|_),w⟩ <;> simp [dy, shuffleSum_cons_cons, H.word_mul]

def dy1 : H1 K →ₗ[K] H1 K := (dy K).restrict (by
  refine supported_le ((supported K EndY).comap (dy K)) ?_
  rintro (_|⟨(_|_),w⟩) h <;> simp [dy]
  exact word_mem h.tail)

lemma dy_ker (P : H1 K) (h : dy K P.val = 0) : P.val ∈ H0 K := by
  let back := H.lift (K := K) fun w => word K (true :: w)
  let f := LinearMap.id - back.comp (dy K)
  have : P.val - back (dy K P.val) ∈ H0 K := by
    refine supported_le (p := EndY) ((supported K Admissible).comap f) ?_ P.property
    rintro (_|⟨(_|_),w⟩) hw <;> simp [f, dy, back] <;> exact word_mem ⟨hw, by simp⟩
  simpa [h] using this

def ySlice : Slice (forget K) (y K)
    (fun n => (grade K n).comap (H1 K).val.toLinearMap) where
  inj _ _ h := Subtype.ext (congrArg (fun P : H1 K => P.val) h)
  D := dy1 K
  ker P h := ⟨⟨_, dy_ker K P (congrArg Subtype.val h)⟩, rfl⟩
  const c := by
    refine Subtype.ext (supported_le (p := Admissible) (dy K).ker ?_ c.prop)
    intro w hw
    simp [dy, hw.2]
  step P := Subtype.ext (dy_step K P.val)
  span W h := Y_span W (fun u => h (spell u).length (grade_word K _))
  init P h := by
    have : grade K 0 ≤ (dy K).ker := supported_le _ (by simp [dy])
    exact Subtype.ext (this (show P.val ∈ grade K 0 from h))
  prev n P h := by
    have : grade K (n+1) ≤ (grade K n).comap (dy K) := by
      refine supported_le _ fun w hw => ?_
      simp only [Submodule.mem_comap, dy, H.lift_word]
      split
      · exact word_mem (by simp [hw])
      · exact zero_mem _
    exact this (show P.val ∈ grade K (n+1) from h)
  next n P h := grade_mul (show P.val ∈ grade K n from h) (grade_word K [true])

variable [CharZero K]

lemma isReg_proj : IsReg (ySlice K).proj := ⟨Slice.proj_x _, Slice.proj_const _⟩

lemma reg_unique : ∃! reg : H1 K →ₐ[K] H0 K, IsReg reg :=
  ⟨_, isReg_proj K, fun _ h =>
    (ySlice K).ext (h.1.trans (isReg_proj K).1.symm)
      (fun c => (h.2 c).trans ((isReg_proj K).2 c).symm)⟩

def regAll : H K →ₐ[K] H0 K := (ySlice K).proj.comp (xSlice K).proj

lemma regAll_Y {reg : H1 K →ₐ[K] H0 K} (h : IsReg reg) (u) :
    regAll K (word K (spell u)) = reg (Y K u) := by
  obtain rfl := (reg_unique K).unique h (isReg_proj K)
  exact congrArg (ySlice K).proj ((xSlice K).proj_const (Y K u))

lemma regAll_Z (i : Index) : regAll K (word K (spell i.val)) = Z K i :=
  (regAll_Y K (isReg_proj K) i.val).trans ((isReg_proj K).2 (Z K i))

lemma regAll_grade (w) : (regAll K (word K w)).val ∈ grade K w.length :=
  (ySlice K).proj_grade ((xSlice K).proj_grade (grade_word K w))

end OAI.NumberTheory.Transcendence.MixedTate.EDS
