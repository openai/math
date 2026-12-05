module

public import OAI.Yamabe.Manifolds.Alternating.Basic

namespace OAI

/-!
# GradedForm forms: basic operations
-/

public section

noncomputable section

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 4096

namespace Yamabe.Manifolds

variable {E F G U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n : ℕ}

namespace GradedForm

lemma pull_apply (f : E →L[ℝ] F) (a : GradedForm F V) (n : ℕ) : pull f a n = Alternating.pull f
    (a n) := rfl

lemma map_apply (f : U →L[ℝ] V) (a : GradedForm E U) (n : ℕ) : map f a n = Alternating.map f
    (a n) := rfl

lemma contract_apply (x : E) (a : GradedForm E V) (n : ℕ) :
    contract x a n = Alternating.contract x (a (n+1)) := rfl

lemma parity_apply (a : GradedForm E V) (n : ℕ) : parity a n = (-1:ℝ)^n • a n := rfl

-- Don't simp-componentwise; simp after evaluating on vectors.
@[simp] lemma pull_eval (f : E →L[ℝ] F) (a : GradedForm F V) (v : Fin n → E) :
    pull f a n v = a n (fun i => f (v i)) := rfl

@[simp] lemma map_eval (f : U →L[ℝ] V) (a : GradedForm E U) (v : Fin n → E) :
    map f a n v = f (a n v) := rfl

@[simp] lemma contract_eval (x : E) (a : GradedForm E V) (v : Fin n → E) :
    contract x a n v = a (n+1) (Fin.cons x v) := rfl

@[simp] lemma parity_eval (a : GradedForm E V) (v : Fin n → E) :
    parity a n v = (-1:ℝ)^n • a n v := rfl

lemma step {a b : GradedForm E V} (h : ∀ x, contract x a n = contract x b n) : a (n+1) = b (n+1) :=
  Alternating.ext_contract h

/-! ### Linearity -/

@[simp] lemma pull_zero (f : E →L[ℝ] F) : pull f (0 : GradedForm F V) = 0 := rfl

@[simp] lemma pull_add (f : E →L[ℝ] F) (a a' : GradedForm F V) :
    pull f (a + a') = pull f a + pull f a' := rfl

@[simp] lemma pull_neg (f : E →L[ℝ] F) (a : GradedForm F V) : pull f (-a) = -pull f a := rfl

@[simp] lemma pull_sub (f : E →L[ℝ] F) (a a' : GradedForm F V) :
    pull f (a - a') = pull f a - pull f a' := rfl

@[simp] lemma pull_smul (f : E →L[ℝ] F) (c : ℝ) (a : GradedForm F V) :
    pull f (c • a) = c • pull f a := rfl

@[simp] lemma map_zero_left (a : GradedForm E U) : map (0 : U →L[ℝ] V) a = 0 := rfl

@[simp] lemma map_add_left (f f' : U →L[ℝ] V) (a : GradedForm E U) :
    map (f + f') a = map f a + map f' a := rfl

@[simp] lemma map_neg_left (f : U →L[ℝ] V) (a : GradedForm E U) : map (-f) a = -map f a := rfl

@[simp] lemma map_sub_left (f f' : U →L[ℝ] V) (a : GradedForm E U) :
    map (f - f') a = map f a - map f' a := rfl

@[simp] lemma map_smul_left (c : ℝ) (f : U →L[ℝ] V) (a : GradedForm E U) :
    map (c • f) a = c • map f a := rfl

@[simp] lemma map_zero_right (f : U →L[ℝ] V) : map f (0 : GradedForm E U) = 0 :=
  funext fun _ => Alternating.map_zero_right f

@[simp] lemma map_add_right (f : U →L[ℝ] V) (a a' : GradedForm E U) :
    map f (a + a') = map f a + map f a' :=
  funext fun n => Alternating.map_add_right f (a n) (a' n)

@[simp] lemma map_neg_right (f : U →L[ℝ] V) (a : GradedForm E U) : map f (-a) = -map f a :=
  funext fun n => Alternating.map_neg_right f (a n)

@[simp] lemma map_sub_right (f : U →L[ℝ] V) (a a' : GradedForm E U) :
    map f (a - a') = map f a - map f a' :=
  funext fun n => Alternating.map_sub_right f (a n) (a' n)

@[simp] lemma map_smul_right (f : U →L[ℝ] V) (c : ℝ) (a : GradedForm E U) :
    map f (c • a) = c • map f a :=
  funext fun n => Alternating.map_smul_right f c (a n)

@[simp] lemma contract_zero_left (a : GradedForm E V) : contract (0 : E) a = 0 :=
  funext fun n => Alternating.contract_zero_left (a (n+1))

@[simp] lemma contract_add_left (x x' : E) (a : GradedForm E V) : contract (x + x') a = contract x a + contract x' a :=
  funext fun n => Alternating.contract_add_left x x' (a (n+1))

@[simp] lemma contract_neg_left (x : E) (a : GradedForm E V) : contract (-x) a = -contract x a :=
  funext fun n => Alternating.contract_neg_left x (a (n+1))

@[simp] lemma contract_sub_left (x x' : E) (a : GradedForm E V) : contract (x - x') a = contract x a - contract x' a :=
  funext fun n => Alternating.contract_sub_left x x' (a (n+1))

@[simp] lemma contract_smul_left (c : ℝ) (x : E) (a : GradedForm E V) : contract (c • x) a = c • contract x a :=
  funext fun n => Alternating.contract_smul_left c x (a (n+1))

@[simp] lemma contract_zero_right (x : E) : contract x (0 : GradedForm E V) = 0 := rfl

@[simp] lemma contract_add_right (x : E) (a a' : GradedForm E V) : contract x (a + a') = contract x a + contract x a' := rfl

@[simp] lemma contract_neg_right (x : E) (a : GradedForm E V) : contract x (-a) = -contract x a := rfl

@[simp] lemma contract_sub_right (x : E) (a a' : GradedForm E V) : contract x (a - a') = contract x a - contract x a' := rfl

@[simp] lemma contract_smul_right (x : E) (c : ℝ) (a : GradedForm E V) : contract x (c • a) = c • contract x a := rfl

@[simp] lemma parity_zero : parity (0 : GradedForm E V) = 0 :=
  funext fun _ => smul_zero _

@[simp] lemma parity_add (a a' : GradedForm E V) : parity (a + a') = parity a + parity a' :=
  funext fun n => smul_add _ (a n) (a' n)

@[simp] lemma parity_neg (a : GradedForm E V) : parity (-a) = -parity a :=
  funext fun n => smul_neg _ (a n)

@[simp] lemma parity_sub (a a' : GradedForm E V) : parity (a - a') = parity a - parity a' :=
  funext fun n => smul_sub _ (a n) (a' n)

@[simp] lemma parity_smul (c : ℝ) (a : GradedForm E V) : parity (c • a) = c • parity a :=
  funext fun n => smul_comm _ c (a n)

/-! ### Relations -/

@[simp] lemma pull_id (a : GradedForm E V) : pull (ContinuousLinearMap.id ℝ E) a = a := rfl

@[simp] lemma pull_one (a : GradedForm E V) : pull (1 : E →L[ℝ] E) a = a := rfl

@[simp] lemma map_id (a : GradedForm E V) : map (ContinuousLinearMap.id ℝ V) a = a := rfl

@[simp] lemma map_one (a : GradedForm E V) : map (1 : V →L[ℝ] V) a = a := rfl

lemma pull_comp (f : F →L[ℝ] G) (g : E →L[ℝ] F) (a : GradedForm G V) :
    pull (f ∘L g) a = pull g (pull f a) := rfl

lemma map_comp (f : V →L[ℝ] W) (g : U →L[ℝ] V) (a : GradedForm E U) :
    map (f ∘L g) a = map f (map g a) := rfl

lemma pull_map (f : E →L[ℝ] F) (g : U →L[ℝ] V) (a : GradedForm F U) :
    pull f (map g a) = map g (pull f a) := rfl

lemma contract_pull (x : E) (f : E →L[ℝ] F) (a : GradedForm F V) :
    contract x (pull f a) = pull f (contract (f x) a) :=
  funext fun n => Alternating.contract_pull x f (a (n+1))

lemma contract_map (x : E) (f : U →L[ℝ] V) (a : GradedForm E U) :
    contract x (map f a) = map f (contract x a) := rfl

@[simp] lemma contract_contract (x : E) (a : GradedForm E V) : contract x (contract x a) = 0 :=
  funext fun n => Alternating.contract_contract x (a (n+2))

lemma contract_swap (x y : E) (a : GradedForm E V) : contract x (contract y a) = -contract y
    (contract x a) :=
  funext fun n => Alternating.contract_swap x y (a (n+2))

@[simp] lemma parity_parity (a : GradedForm E V) : parity (parity a) = a := by
  funext n
  simp [parity_apply, smul_smul, ← mul_pow]

@[simp] lemma parity_zero_apply (a : GradedForm E V) : parity a 0 = a 0 := by simp [parity_apply]

lemma parity_pull (f : E →L[ℝ] F) (a : GradedForm F V) :
    parity (pull f a) = pull f (parity a) := rfl

lemma parity_map (f : U →L[ℝ] V) (a : GradedForm E U) :
    parity (map f a) = map f (parity a) :=
  funext fun n => (Alternating.map_smul_right f _ (a n)).symm

lemma contract_parity (x : E) (a : GradedForm E V) : contract x (parity a) = -parity
    (contract x a) := by
  funext n
  simp [contract_apply, parity_apply, pow_succ]

end GradedForm

namespace Alternating

/-! ### `mix`: inclusion of homogeneous forms -/

@[simp] lemma toGraded_same (a : Alternating E V n) : toGraded a n = a := Pi.single_eq_same _ _

lemma toGraded_ne (a : Alternating E V m) (h : n ≠ m) : toGraded a n = 0 := Pi.single_eq_of_ne h _

lemma ext_toGraded {a b : Alternating E V n} (h : toGraded a = toGraded b) : a = b := by
  simpa only [toGraded_same] using congrFun h n

lemma toGraded_injective : Function.Injective (toGraded : Alternating E V n → GradedForm E V) := fun _ _ => ext_toGraded

lemma toGraded_castDegree (h : m = n) (a : Alternating E V m) : toGraded
    (castDegree h a) = toGraded a := by
  subst h; rfl

@[expose] def toGradedL : Alternating E V n →L[ℝ] GradedForm E V :=
  ContinuousLinearMap.single ℝ (Alternating E V) n

@[simp] lemma toGradedL_apply (a : Alternating E V n) : toGradedL a = toGraded a := rfl

@[simp] lemma toGraded_zero : toGraded (0 : Alternating E V n) = 0 :=
  map_zero (toGradedL (E := E) (V := V) (n := n))

@[simp] lemma toGraded_add (a a' : Alternating E V n) : toGraded (a + a') = toGraded a + toGraded a' :=
  map_add (toGradedL (E := E) (V := V) (n := n)) a a'

@[simp] lemma toGraded_neg (a : Alternating E V n) : toGraded (-a) = -toGraded a :=
  map_neg (toGradedL (E := E) (V := V) (n := n)) a

@[simp] lemma toGraded_sub (a a' : Alternating E V n) : toGraded (a - a') = toGraded a - toGraded a' :=
  map_sub (toGradedL (E := E) (V := V) (n := n)) a a'

@[simp] lemma toGraded_smul (c : ℝ) (a : Alternating E V n) : toGraded (c • a) = c • toGraded a :=
  map_smul (toGradedL (E := E) (V := V) (n := n)) c a

lemma toGraded_sum {ι : Type*} (s : Finset ι) (a : ι → Alternating E V n) :
    toGraded (∑ i ∈ s, a i) = ∑ i ∈ s, toGraded (a i) :=
  map_sum (toGradedL (E := E) (V := V) (n := n)) a s

lemma toGraded_pull (f : E →L[ℝ] F) (a : Alternating F V m) : toGraded
    (pull f a) = GradedForm.pull f (toGraded a) := by
  funext n
  rw [GradedForm.pull_apply]
  by_cases h : n = m
  · subst h; rw [toGraded_same, toGraded_same]
  · rw [toGraded_ne _ h, toGraded_ne _ h, pull_zero]

lemma toGraded_map (f : U →L[ℝ] V) (a : Alternating E U m) : toGraded
    (map f a) = GradedForm.map f (toGraded a) := by
  funext n
  rw [GradedForm.map_apply]
  by_cases h : n = m
  · subst h; rw [toGraded_same, toGraded_same]
  · rw [toGraded_ne _ h, toGraded_ne _ h, map_zero_right]

lemma toGraded_contract (x : E) (a : Alternating E V (m+1)) : toGraded
    (contract x a) = GradedForm.contract x (toGraded a) := by
  funext n
  rw [GradedForm.contract_apply]
  by_cases h : n = m
  · subst h; rw [toGraded_same, toGraded_same]
  · rw [toGraded_ne _ h, toGraded_ne _ (mt Nat.succ.inj h), contract_zero_right]

end Alternating

namespace GradedForm

@[simp] lemma contract_mix_zero (x : E) (a : Alternating E V 0) : contract x (Alternating.toGraded a) = 0 := by
  funext n
  rw [contract_apply, Alternating.toGraded_ne _ (Nat.succ_ne_zero _), Alternating.contract_zero_right]
  rfl

lemma contract_mix_succ (x : E) (a : Alternating E V (n+1)) : contract x
    (Alternating.toGraded a) = Alternating.toGraded (Alternating.contract x a) :=
  (Alternating.toGraded_contract ..).symm

@[simp] lemma parity_mix (a : Alternating E V m) : parity (Alternating.toGraded a) = (-1:ℝ)^m • Alternating.toGraded a := by
  funext n
  rw [parity_apply, Pi.smul_apply]
  by_cases h : n = m
  · subst h; rfl
  · rw [Alternating.toGraded_ne _ h, smul_zero, smul_zero]

end GradedForm

end Yamabe.Manifolds

end

end

end OAI
