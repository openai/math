module

public import OAI.Yamabe.Manifolds.Alternating.Forms

namespace OAI

/-! # Basic operations on homogeneous forms -/

public section

noncomputable section

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 4096

namespace Yamabe.Manifolds.Alternating

variable {E F G U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n : ℕ}

/-! ### Linearity -/

@[expose] def castDegreeL (h : m = n) : Alternating E V m ≃ₗᵢ[ℝ] Alternating E V n :=
  h ▸ LinearIsometryEquiv.refl ℝ _

@[simp] lemma castDegreeL_apply (h : m = n) (a : Alternating E V m) : castDegreeL h a = castDegree h a := by subst h; rfl

@[simp] lemma of0_zero : of0 (E := E) (0 : V) = 0 := rfl

@[simp] lemma of0_add (v v' : V) : of0 (E := E) (v + v') = of0 (E := E) v + of0 (E := E) v' := rfl

@[simp] lemma of0_neg (v : V) : of0 (E := E) (-v) = -of0 (E := E) v := rfl

@[simp] lemma of0_sub (v v' : V) : of0 (E := E) (v - v') = of0 (E := E) v - of0 (E := E) v' := rfl

@[simp] lemma of0_smul (c : ℝ) (v : V) : of0 (E := E) (c • v) = c • of0 (E := E) v := rfl

lemma of0_sum {ι : Type*} (s : Finset ι) (v : ι → V) :
    of0 (E := E) (∑ i ∈ s, v i) = ∑ i ∈ s, of0 (E := E) (v i) :=
  map_sum (equiv0 (E := E)) v s

@[simp] lemma to0_zero : to0 (0 : Alternating E V 0) = 0 := rfl

@[simp] lemma to0_add (a a' : Alternating E V 0) : to0 (a + a') = to0 a + to0 a' := rfl

@[simp] lemma to0_neg (a : Alternating E V 0) : to0 (-a) = -to0 a := rfl

@[simp] lemma to0_sub (a a' : Alternating E V 0) : to0 (a - a') = to0 a - to0 a' := rfl

@[simp] lemma to0_smul (c : ℝ) (a : Alternating E V 0) : to0 (c • a) = c • to0 a := rfl

lemma to0_sum {ι : Type*} (s : Finset ι) (a : ι → Alternating E V 0) :
    to0 (∑ i ∈ s, a i) = ∑ i ∈ s, to0 (a i) :=
  map_sum equiv0.symm a s

@[simp] lemma of1_zero : of1 (0 : E →L[ℝ] V) = 0 := rfl

@[simp] lemma of1_add (f f' : E →L[ℝ] V) : of1 (f + f') = of1 f + of1 f' := rfl

@[simp] lemma of1_neg (f : E →L[ℝ] V) : of1 (-f) = -of1 f := rfl

@[simp] lemma of1_sub (f f' : E →L[ℝ] V) : of1 (f - f') = of1 f - of1 f' := rfl

@[simp] lemma of1_smul (c : ℝ) (f : E →L[ℝ] V) : of1 (c • f) = c • of1 f := rfl

lemma of1_sum {ι : Type*} (s : Finset ι) (f : ι → E →L[ℝ] V) :
    of1 (∑ i ∈ s, f i) = ∑ i ∈ s, of1 (f i) :=
  map_sum equiv1 f s

@[simp] lemma to1_zero : to1 (0 : Alternating E V 1) = 0 := rfl

@[simp] lemma to1_add (a a' : Alternating E V 1) : to1 (a + a') = to1 a + to1 a' := rfl

@[simp] lemma to1_neg (a : Alternating E V 1) : to1 (-a) = -to1 a := rfl

@[simp] lemma to1_sub (a a' : Alternating E V 1) : to1 (a - a') = to1 a - to1 a' := rfl

@[simp] lemma to1_smul (c : ℝ) (a : Alternating E V 1) : to1 (c • a) = c • to1 a := rfl

lemma to1_sum {ι : Type*} (s : Finset ι) (a : ι → Alternating E V 1) :
    to1 (∑ i ∈ s, a i) = ∑ i ∈ s, to1 (a i) :=
  map_sum equiv1.symm a s

@[simp] lemma pull_zero (f : E →L[ℝ] F) : pull f (0 : Alternating F V n) = 0 := rfl

@[simp] lemma pull_add (f : E →L[ℝ] F) (a a' : Alternating F V n) :
    pull f (a + a') = pull f a + pull f a' := rfl

@[simp] lemma pull_neg (f : E →L[ℝ] F) (a : Alternating F V n) : pull f (-a) = -pull f a := rfl

@[simp] lemma pull_sub (f : E →L[ℝ] F) (a a' : Alternating F V n) :
    pull f (a - a') = pull f a - pull f a' := rfl

@[simp] lemma pull_smul (f : E →L[ℝ] F) (c : ℝ) (a : Alternating F V n) :
    pull f (c • a) = c • pull f a := rfl

lemma pull_sum (f : E →L[ℝ] F) {ι : Type*} (s : Finset ι) (a : ι → Alternating F V n) :
    pull f (∑ i ∈ s, a i) = ∑ i ∈ s, pull f (a i) :=
  map_sum (pullL f) a s

@[simp] lemma map_zero_left (a : Alternating E U n) : map (0 : U →L[ℝ] V) a = 0 := rfl

@[simp] lemma map_add_left (f f' : U →L[ℝ] V) (a : Alternating E U n) :
    map (f + f') a = map f a + map f' a := rfl

@[simp] lemma map_neg_left (f : U →L[ℝ] V) (a : Alternating E U n) : map (-f) a = -map f a := rfl

@[simp] lemma map_sub_left (f f' : U →L[ℝ] V) (a : Alternating E U n) :
    map (f - f') a = map f a - map f' a := rfl

@[simp] lemma map_smul_left (c : ℝ) (f : U →L[ℝ] V) (a : Alternating E U n) :
    map (c • f) a = c • map f a := rfl

lemma map_sum_left {ι : Type*} (s : Finset ι) (f : ι → U →L[ℝ] V) (a : Alternating E U n) :
    map (∑ i ∈ s, f i) a = ∑ i ∈ s, map (f i) a :=
  map_sum ((mapL (E := E) (U := U) (V := V) (n := n)).flip a) f s

@[simp] lemma map_zero_right (f : U →L[ℝ] V) : map f (0 : Alternating E U n) = 0 :=
  map_zero (mapL f)

@[simp] lemma map_add_right (f : U →L[ℝ] V) (a a' : Alternating E U n) :
    map f (a + a') = map f a + map f a' :=
  map_add (mapL f) a a'

@[simp] lemma map_neg_right (f : U →L[ℝ] V) (a : Alternating E U n) : map f (-a) = -map f a :=
  map_neg (mapL f) a

@[simp] lemma map_sub_right (f : U →L[ℝ] V) (a a' : Alternating E U n) :
    map f (a - a') = map f a - map f a' :=
  map_sub (mapL f) a a'

@[simp] lemma map_smul_right (f : U →L[ℝ] V) (c : ℝ) (a : Alternating E U n) :
    map f (c • a) = c • map f a :=
  map_smul (mapL f) c a

lemma map_sum_right (f : U →L[ℝ] V) {ι : Type*} (s : Finset ι) (a : ι → Alternating E U n) :
    map f (∑ i ∈ s, a i) = ∑ i ∈ s, map f (a i) :=
  map_sum (mapL f) a s

@[simp] lemma contract_zero_left (a : Alternating E V (n + 1)) : contract (0 : E) a = 0 :=
  map_zero a.curryLeft

@[simp] lemma contract_add_left (x x' : E) (a : Alternating E V (n + 1)) : contract (x + x') a = contract x a + contract x' a :=
  map_add a.curryLeft x x'

@[simp] lemma contract_neg_left (x : E) (a : Alternating E V (n + 1)) : contract (-x) a = -contract x a :=
  map_neg a.curryLeft x

@[simp] lemma contract_sub_left (x x' : E) (a : Alternating E V (n + 1)) : contract (x - x') a = contract x a - contract x' a :=
  map_sub a.curryLeft x x'

@[simp] lemma contract_smul_left (c : ℝ) (x : E) (a : Alternating E V (n + 1)) : contract (c • x) a = c • contract x a :=
  map_smul a.curryLeft c x

lemma contract_sum_left {ι : Type*} (s : Finset ι) (x : ι → E) (a : Alternating E V (n + 1)) :
    contract (∑ i ∈ s, x i) a = ∑ i ∈ s, contract (x i) a :=
  map_sum a.curryLeft x s

@[simp] lemma contract_zero_right (x : E) : contract x (0 : Alternating E V (n + 1)) = 0 := rfl

@[simp] lemma contract_add_right (x : E) (a a' : Alternating E V (n + 1)) :
    contract x (a + a') = contract x a + contract x a' := rfl

@[simp] lemma contract_neg_right (x : E) (a : Alternating E V (n + 1)) : contract x (-a) = -contract x a := rfl

@[simp] lemma contract_sub_right (x : E) (a a' : Alternating E V (n + 1)) :
    contract x (a - a') = contract x a - contract x a' := rfl

@[simp] lemma contract_smul_right (x : E) (c : ℝ) (a : Alternating E V (n + 1)) :
    contract x (c • a) = c • contract x a := rfl

lemma contract_sum_right (x : E) {ι : Type*} (s : Finset ι) (a : ι → Alternating E V (n + 1)) :
    contract x (∑ i ∈ s, a i) = ∑ i ∈ s, contract x (a i) :=
  map_sum (contractL x) a s

@[simp] lemma castDegree_zero (h : m = n) : castDegree h (0 : Alternating E V m) = 0 := by subst h; rfl

@[simp] lemma castDegree_add (h : m = n) (a a' : Alternating E V m) :
    castDegree h (a + a') = castDegree h a + castDegree h a' := by subst h; rfl

@[simp] lemma castDegree_neg (h : m = n) (a : Alternating E V m) : castDegree h (-a) = -castDegree h a := by subst h; rfl

@[simp] lemma castDegree_sub (h : m = n) (a a' : Alternating E V m) :
    castDegree h (a - a') = castDegree h a - castDegree h a' := by subst h; rfl

@[simp] lemma castDegree_smul (h : m = n) (c : ℝ) (a : Alternating E V m) :
    castDegree h (c • a) = c • castDegree h a := by subst h; rfl

lemma castDegree_sum (h : m = n) {ι : Type*} (s : Finset ι) (a : ι → Alternating E V m) :
    castDegree h (∑ i ∈ s, a i) = ∑ i ∈ s, castDegree h (a i) := by subst h; rfl

/-! ### Degrees zero and one -/

@[simp] lemma equiv0_apply (v : V) : equiv0 v = of0 (E := E) v := rfl

@[simp] lemma equiv0_symm_apply (a : Alternating E V 0) : equiv0.symm a = to0 a := rfl

@[simp] lemma equiv1_apply (f : E →L[ℝ] V) : equiv1 f = of1 f := rfl

@[simp] lemma equiv1_symm_apply (a : Alternating E V 1) : equiv1.symm a = to1 a := rfl

@[simp] lemma to0_of0 (v : V) : to0 (of0 (E := E) v) = v := rfl

@[simp] lemma of0_to0 (a : Alternating E V 0) : of0 (to0 a) = a := equiv0.apply_symm_apply a

@[simp] lemma to1_of1 (f : E →L[ℝ] V) : to1 (of1 f) = f := rfl

@[simp] lemma of1_to1 (a : Alternating E V 1) : of1 (to1 a) = a := equiv1.apply_symm_apply a

@[simp] lemma norm_of0 (v : V) : ‖of0 (E := E) v‖ = ‖v‖ := (equiv0 (E := E)).norm_map v

@[simp] lemma norm_to0 (a : Alternating E V 0) : ‖to0 a‖ = ‖a‖ := equiv0.symm.norm_map a

@[simp] lemma norm_of1 (f : E →L[ℝ] V) : ‖of1 f‖ = ‖f‖ := equiv1.norm_map f

@[simp] lemma norm_to1 (a : Alternating E V 1) : ‖to1 a‖ = ‖a‖ := equiv1.symm.norm_map a

lemma ext0 {a b : Alternating E V 0} (h : to0 a = to0 b) : a = b := equiv0.symm.injective h

lemma ext1' {a b : Alternating E V 1} (h : to1 a = to1 b) : a = b := equiv1.symm.injective h

@[simp] lemma of0_apply (v : V) (x : Fin 0 → E) : of0 v x = v := rfl

lemma apply_eq_to0 (a : Alternating E V 0) (x : Fin 0 → E) : a x = to0 a :=
  congrArg a (Subsingleton.elim ..)

@[simp] lemma of1_apply (f : E →L[ℝ] V) (x : Fin 1 → E) : of1 f x = f (x 0) := rfl

@[simp] lemma to1_apply (a : Alternating E V 1) (x : E) : to1 a x = a (fun _ => x) := rfl

lemma apply_eq_to1 (a : Alternating E V 1) (x : Fin 1 → E) : a x = to1 a (x 0) :=
  congrArg a (funext fun i => congrArg x (Subsingleton.elim i 0))

/-! ### Composition -/

@[simp] lemma pullL_apply (f : E →L[ℝ] F) (a : Alternating F V n) : pullL f a = pull f a := rfl

@[simp] lemma mapL_apply (f : U →L[ℝ] V) (a : Alternating E U n) : mapL f a = map f a := rfl

@[simp] lemma pull_apply (f : E →L[ℝ] F) (a : Alternating F V n) (v : Fin n → E) :
    pull f a v = a (fun i => f (v i)) := rfl

@[simp] lemma map_apply (f : U →L[ℝ] V) (a : Alternating E U n) (v : Fin n → E) :
    map f a v = f (a v) := rfl

@[simp] lemma pull_id (a : Alternating E V n) : pull (ContinuousLinearMap.id ℝ E) a = a := rfl

@[simp] lemma pull_one (a : Alternating E V n) : pull (1 : E →L[ℝ] E) a = a := rfl

@[simp] lemma map_id (a : Alternating E V n) : map (ContinuousLinearMap.id ℝ V) a = a := rfl

@[simp] lemma map_one (a : Alternating E V n) : map (1 : V →L[ℝ] V) a = a := rfl

lemma pull_comp (f : F →L[ℝ] G) (g : E →L[ℝ] F) (a : Alternating G V n) :
    pull (f ∘L g) a = pull g (pull f a) := rfl

lemma map_comp (f : V →L[ℝ] W) (g : U →L[ℝ] V) (a : Alternating E U n) :
    map (f ∘L g) a = map f (map g a) := rfl

lemma pull_map (f : E →L[ℝ] F) (g : U →L[ℝ] V) (a : Alternating F U n) :
    pull f (map g a) = map g (pull f a) := rfl

@[simp] lemma pull_of0 (f : E →L[ℝ] F) (v : V) : pull f (of0 v) = of0 v := rfl

@[simp] lemma map_of0 (f : U →L[ℝ] V) (u : U) : map f (of0 (E := E) u) = of0 (f u) := rfl

@[simp] lemma pull_of1 (f : E →L[ℝ] F) (g : F →L[ℝ] V) :
    pull f (of1 g) = of1 (g ∘L f) := rfl

@[simp] lemma map_of1 (f : U →L[ℝ] V) (g : E →L[ℝ] U) :
    map f (of1 g) = of1 (f ∘L g) := rfl

@[simp] lemma to0_pull (f : E →L[ℝ] F) (a : Alternating F V 0) : to0 (pull f a) = to0 a :=
  apply_eq_to0 _ _

@[simp] lemma to0_map (f : U →L[ℝ] V) (a : Alternating E U 0) : to0 (map f a) = f (to0 a) := rfl

@[simp] lemma to1_pull (f : E →L[ℝ] F) (a : Alternating F V 1) : to1 (pull f a) = to1 a ∘L f := rfl

@[simp] lemma to1_map (f : U →L[ℝ] V) (a : Alternating E U 1) : to1 (map f a) = f ∘L to1 a := rfl

lemma norm_pull_le (f : E →L[ℝ] F) (a : Alternating F V n) : ‖pull f a‖ ≤ ‖a‖ * ‖f‖ ^ n := by
  simpa only [pull, Fintype.card_fin] using a.norm_compContinuousLinearMap_le f

lemma norm_map_le (f : U →L[ℝ] V) (a : Alternating E U n) : ‖map f a‖ ≤ ‖f‖ * ‖a‖ :=
  f.norm_compContinuousAlternatingMap_le a

/-! ### Insertion -/

@[simp] lemma contractL_apply (x : E) (a : Alternating E V (n+1)) : contractL x a = contract x a := rfl

@[simp] lemma contract_apply (x : E) (a : Alternating E V (n+1)) (v : Fin n → E) :
    contract x a v = a (Fin.cons x v) := rfl

lemma apply_eq_contract (a : Alternating E V (n+1)) (v : Fin (n+1) → E) :
    a v = contract (v 0) a (fun i => v i.succ) :=
  congrArg a (Fin.cons_self_tail v).symm

lemma ext_contract {a b : Alternating E V (n+1)} (h : ∀ x, contract x a = contract x b) : a = b := by
  ext v
  rw [apply_eq_contract a, apply_eq_contract b, h]

@[simp] lemma contract_contract (x : E) (a : Alternating E V (n+2)) : contract x (contract x a) = 0 :=
  a.curryLeft_same x

lemma contract_swap (x y : E) (a : Alternating E V (n+2)) : contract x
    (contract y a) = -contract y (contract x a) := by
  rw [eq_neg_iff_add_eq_zero]
  have h := contract_contract (x + y) a
  rw [contract_add_left, contract_add_left, contract_add_right, contract_add_right, contract_contract, contract_contract,
    zero_add, add_zero] at h
  exact h

lemma contract_pull (x : E) (f : E →L[ℝ] F) (a : Alternating F V (n+1)) :
    contract x (pull f a) = pull f (contract (f x) a) :=
  a.curryLeft_compContinuousLinearMap f x

lemma contract_map (x : E) (f : U →L[ℝ] V) (a : Alternating E U (n+1)) :
    contract x (map f a) = map f (contract x a) := rfl

@[simp] lemma contract_of1 (x : E) (f : E →L[ℝ] V) : contract x (of1 f) = of0 (f x) := rfl

lemma to0_contract (x : E) (a : Alternating E V 1) : to0 (contract x a) = to1 a x :=
  apply_eq_to1 a _

lemma norm_contract_le (x : E) (a : Alternating E V (n+1)) : ‖contract x a‖ ≤ ‖a‖ * ‖x‖ := by
  simpa only [ContinuousAlternatingMap.norm_curryLeft, contract] using a.curryLeft.le_opNorm x

/-! ### Degree casts -/

@[simp] lemma castDegree_rfl (a : Alternating E V n) : castDegree (show n = n from rfl) a = a := rfl

@[simp] lemma castDegree_castDegree {k : ℕ} (h : m = n) (h' : k = m) (a : Alternating E V k) :
    castDegree h (castDegree h' a) = castDegree (h'.trans h) a := by subst h h'; rfl

@[simp] lemma castDegree_apply (h : m = n) (a : Alternating E V m) (v : Fin n → E) :
    castDegree h a v = a (fun i => v (i.cast h)) := by subst h; rfl

@[simp] lemma norm_castDegree (h : m = n) (a : Alternating E V m) : ‖castDegree h a‖ = ‖a‖ := by subst h; rfl

lemma pull_castDegree (f : E →L[ℝ] F) (h : m = n) (a : Alternating F V m) :
    pull f (castDegree h a) = castDegree h (pull f a) := by subst h; rfl

lemma map_castDegree (f : U →L[ℝ] V) (h : m = n) (a : Alternating E U m) :
    map f (castDegree h a) = castDegree h (map f a) := by subst h; rfl

lemma contract_castDegree (x : E) (h : m+1 = n+1) (a : Alternating E V (m+1)) :
    contract x (castDegree h a) = castDegree (Nat.succ.inj h) (contract x a) := by
  obtain rfl := Nat.succ.inj h
  rfl

@[simp] lemma castDegree_inj (h : m = n) {a b : Alternating E V m} :
    castDegree h a = castDegree h b ↔ a = b := by subst h; rfl

@[simp] lemma castDegree_eq_zero (h : m = n) (a : Alternating E V m) :
    castDegree h a = 0 ↔ a = 0 := by subst h; rfl

lemma castDegree_eq_iff (h : m = n) {a : Alternating E V m} {b : Alternating E V n} :
    castDegree h a = b ↔ a = castDegree h.symm b := by subst h; rfl

end Yamabe.Manifolds.Alternating

end

end

end OAI
