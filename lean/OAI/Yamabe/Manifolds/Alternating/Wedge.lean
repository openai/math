module

public import OAI.Yamabe.Manifolds.GradedForm.GradedWedge

namespace OAI

/-!
# Exterior algebra on forms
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

lemma parity_wedge (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    parity (wedge B a b) = wedge B (parity a) (parity b) := by
  funext n
  induction n generalizing a b with
  | zero => ext v; simp
  | succ n ih =>
    apply step; intro x
    simp only [contract_parity, contract_wedge, parity_add, wedge_neg_left, wedge_neg_right,
      Pi.neg_apply, Pi.add_apply, ih, parity_parity, neg_add]

lemma pull_wedge (f : E →L[ℝ] F) (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm F U) (b : GradedForm F V) :
    pull f (wedge B a b) = wedge B (pull f a) (pull f b) := by
  funext n
  induction n generalizing a b with
  | zero => ext v; simp
  | succ n ih =>
    apply step; intro x
    simp only [contract_pull, contract_wedge, pull_add, parity_pull, Pi.add_apply, ih]

lemma map_wedge (f : W →L[ℝ] F) (B : U →L[ℝ] V →L[ℝ] W) (C : U →L[ℝ] V →L[ℝ] F)
    (h : ∀ x y, f (B x y) = C x y) (a : GradedForm E U) (b : GradedForm E V) :
    map f (wedge B a b) = wedge C a b := by
  funext n
  induction n generalizing a b with
  | zero => ext v; simp [h]
  | succ n ih =>
    apply step; intro x
    simp only [contract_map, contract_wedge, map_add_right, Pi.add_apply, ih]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma map_wedge_map (t : W →L[ℝ] H) (B : U →L[ℝ] V →L[ℝ] W) (C : F →L[ℝ] G →L[ℝ] H)
    (f : U →L[ℝ] F) (g : V →L[ℝ] G) (h : ∀ x y, t (B x y) = C (f x) (g y))
    (a : GradedForm E U) (b : GradedForm E V) :
    map t (wedge B a b) = wedge C (map f a) (map g b) := by
  funext n
  induction n generalizing a b with
  | zero => ext v; simp [h]
  | succ n ih =>
    apply step; intro x
    simp only [contract_map, contract_wedge, map_add_right, parity_map, Pi.add_apply, ih]

lemma wedge_map_left (B : F →L[ℝ] V →L[ℝ] W) (f : U →L[ℝ] F) (C : U →L[ℝ] V →L[ℝ] W)
    (h : ∀ x y, B (f x) y = C x y) (a : GradedForm E U) (b : GradedForm E V) :
    wedge B (map f a) b = wedge C a b :=
  (map_wedge_map 1 C B f 1 (fun x y => (h x y).symm) a b).symm

lemma wedge_map_right (B : U →L[ℝ] F →L[ℝ] W) (f : V →L[ℝ] F) (C : U →L[ℝ] V →L[ℝ] W)
    (h : ∀ x y, B x (f y) = C x y) (a : GradedForm E U) (b : GradedForm E V) :
    wedge B a (map f b) = wedge C a b :=
  (map_wedge_map 1 C B 1 f (fun x y => (h x y).symm) a b).symm

lemma wedge_assoc (B : F →L[ℝ] W →L[ℝ] H) (C : U →L[ℝ] V →L[ℝ] F)
    (D : U →L[ℝ] G →L[ℝ] H) (J : V →L[ℝ] W →L[ℝ] G)
    (h : ∀ x y z, B (C x y) z = D x (J y z))
    (a : GradedForm E U) (b : GradedForm E V) (c : GradedForm E W) :
    wedge B (wedge C a b) c = wedge D a (wedge J b c) := by
  funext n
  induction n generalizing a b c with
  | zero => ext v; simp [h]
  | succ n ih =>
    apply step; intro x
    simp only [contract_wedge, parity_wedge, wedge_add_left, wedge_add_right, Pi.add_apply, ih,
      add_assoc]

lemma wedge_deg0_left (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 0) (b : GradedForm E V) :
    wedge B (Alternating.toGraded a) b = map (B (Alternating.to0 a)) b := by
  funext n
  induction n generalizing b with
  | zero =>
    ext v
    rw [wedge_zero_eval, Alternating.toGraded_same, map_eval, Alternating.apply_eq_to0 a]
  | succ n ih =>
    apply step; intro x
    rw [contract_wedge, contract_map, contract_mix_zero, wedge_zero_left, zero_add, parity_mix,
      pow_zero, one_smul, ih]

private lemma comm_pair (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) (n : ℕ) :
    (parity a = a → wedge B a b n = wedge B.flip b a n) ∧
    (parity a = -a → wedge B a b n = wedge B.flip (parity b) a n) := by
  induction n generalizing a b with
  | zero => constructor <;> intro _ <;> ext v <;> simp
  | succ n ih =>
    constructor
    · intro ha; apply step; intro x
      have he : parity (contract x a) = -contract x a := by
        apply neg_injective; rw [neg_neg, ← contract_parity, ha]
      rw [contract_wedge, contract_wedge, Pi.add_apply, Pi.add_apply, ha,
        (ih _ _).2 he, (ih _ _).1 ha, add_comm]
    · intro ha; apply step; intro x
      have he : parity (contract x a) = contract x a := by
        apply neg_injective; rw [← contract_parity, ha, contract_neg_right]
      rw [contract_wedge, contract_wedge, contract_parity, parity_parity, ha,
        wedge_neg_left, wedge_neg_left, Pi.add_apply, Pi.add_apply,
        Pi.neg_apply, Pi.neg_apply, (ih _ _).1 he, (ih _ _).2 ha, add_comm]

lemma wedge_comm_even (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V)
    (h : parity a = a) : wedge B a b = wedge B.flip b a :=
  funext fun n => (comm_pair B a b n).1 h

lemma wedge_comm_odd (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V)
    (h : parity a = -a) : wedge B a b = wedge B.flip (parity b) a :=
  funext fun n => (comm_pair B a b n).2 h

lemma wedge_comm (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    wedge B (Alternating.toGraded a) (Alternating.toGraded b) = (-1:ℝ)^(m*n) • wedge B.flip (Alternating.toGraded b) (Alternating.toGraded a) := by
  rw [pow_mul]
  rcases neg_one_pow_eq_or ℝ m with h|h
  · rw [h, one_pow, one_smul]
    apply wedge_comm_even
    rw [parity_mix, h, one_smul]
  · rw [wedge_comm_odd, parity_mix, wedge_smul_left, h]
    rw [parity_mix, h, neg_one_smul]

lemma wedge_deg0_right (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : Alternating E V 0) :
    wedge B a (Alternating.toGraded b) = map (B.flip (Alternating.to0 b)) a := by
  rw [← wedge_deg0_left, wedge_comm_even B.flip, ContinuousLinearMap.flip_flip]
  rw [parity_mix, pow_zero, one_smul]

lemma wedge_ne (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n)
    {k : ℕ} (h : k ≠ m+n) : wedge B (Alternating.toGraded a) (Alternating.toGraded b) k = 0 := by
  induction k generalizing m n with
  | zero =>
    ext v
    rw [wedge_zero_eval]
    by_cases hm : 0 = m
    · rw [Alternating.toGraded_ne b (by omega)]
      simp
    · rw [Alternating.toGraded_ne a hm]
      simp
  | succ k ih =>
    apply Alternating.ext_contract; intro x
    rw [Alternating.contract_zero_right, ← contract_apply, contract_wedge, Pi.add_apply]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · cases m with
      | zero => rw [contract_mix_zero, wedge_zero_left]; rfl
      | succ m =>
        rw [contract_mix_succ]
        exact ih _ _ (by omega)
    · cases n with
      | zero => rw [contract_mix_zero, wedge_zero_right]; rfl
      | succ n =>
        rw [contract_mix_succ, parity_mix, wedge_smul_left, Pi.smul_apply, ih, smul_zero]
        omega

end GradedForm

namespace Alternating

lemma toGraded_wedge (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    toGraded (wedge B a b) = GradedForm.wedge B (toGraded a) (toGraded b) := by
  funext k
  by_cases h : k = m+n
  · subst h; rw [toGraded_same]; rfl
  · rw [toGraded_ne _ h, GradedForm.wedge_ne _ _ _ h]

/-! ### Linearity in each of the three arguments -/

@[simp] lemma wedge_zero_coeff (a : Alternating E U m) (b : Alternating E V n) :
    wedge (0 : U →L[ℝ] V →L[ℝ] W) a b = 0 := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_zero, GradedForm.wedge_zero_coeff]

@[simp] lemma wedge_add_coeff (B B' : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    wedge (B + B') a b = wedge B a b + wedge B' a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_add, GradedForm.wedge_add_coeff]

@[simp] lemma wedge_neg_coeff (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    wedge (-B) a b = -wedge B a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_neg, GradedForm.wedge_neg_coeff]

@[simp] lemma wedge_sub_coeff (B B' : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    wedge (B - B') a b = wedge B a b - wedge B' a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_sub, GradedForm.wedge_sub_coeff]

@[simp] lemma wedge_smul_coeff (c : ℝ) (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    wedge (c • B) a b = c • wedge B a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_smul, GradedForm.wedge_smul_coeff]

@[simp] lemma wedge_zero_left (B : U →L[ℝ] V →L[ℝ] W) (b : Alternating E V n) :
    wedge B (0 : Alternating E U m) b = 0 := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_zero, GradedForm.wedge_zero_left]

@[simp] lemma wedge_add_left (B : U →L[ℝ] V →L[ℝ] W) (a a' : Alternating E U m) (b : Alternating E V n) :
    wedge B (a + a') b = wedge B a b + wedge B a' b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_add, GradedForm.wedge_add_left]

@[simp] lemma wedge_neg_left (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    wedge B (-a) b = -wedge B a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_neg, GradedForm.wedge_neg_left]

@[simp] lemma wedge_sub_left (B : U →L[ℝ] V →L[ℝ] W) (a a' : Alternating E U m) (b : Alternating E V n) :
    wedge B (a - a') b = wedge B a b - wedge B a' b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_sub, GradedForm.wedge_sub_left]

@[simp] lemma wedge_smul_left (B : U →L[ℝ] V →L[ℝ] W) (c : ℝ) (a : Alternating E U m) (b : Alternating E V n) :
    wedge B (c • a) b = c • wedge B a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_smul, GradedForm.wedge_smul_left]

@[simp] lemma wedge_zero_right (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) :
    wedge B a (0 : Alternating E V n) = 0 := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_zero, GradedForm.wedge_zero_right]

@[simp] lemma wedge_add_right (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b b' : Alternating E V n) :
    wedge B a (b + b') = wedge B a b + wedge B a b' := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_add, GradedForm.wedge_add_right]

@[simp] lemma wedge_neg_right (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    wedge B a (-b) = -wedge B a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_neg, GradedForm.wedge_neg_right]

@[simp] lemma wedge_sub_right (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b b' : Alternating E V n) :
    wedge B a (b - b') = wedge B a b - wedge B a b' := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_sub, GradedForm.wedge_sub_right]

@[simp] lemma wedge_smul_right (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (c : ℝ) (b : Alternating E V n) :
    wedge B a (c • b) = c • wedge B a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_smul, GradedForm.wedge_smul_right]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ}

/-! ### Naturality, associativity, commutativity -/

lemma pull_wedge (f : E →L[ℝ] F) (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating F U m)
    (b : Alternating F V n) :
    pull f (wedge B a b) = wedge B (pull f a) (pull f b) := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_pull]
  exact GradedForm.pull_wedge ..

lemma map_wedge (f : W →L[ℝ] F) (B : U →L[ℝ] V →L[ℝ] W) (C : U →L[ℝ] V →L[ℝ] F)
    (h : ∀ x y, f (B x y) = C x y) (a : Alternating E U m) (b : Alternating E V n) :
    map f (wedge B a b) = wedge C a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_map]
  exact GradedForm.map_wedge f B C h _ _

lemma map_wedge_map (t : W →L[ℝ] H) (B : U →L[ℝ] V →L[ℝ] W) (C : F →L[ℝ] G →L[ℝ] H)
    (f : U →L[ℝ] F) (g : V →L[ℝ] G) (h : ∀ x y, t (B x y) = C (f x) (g y))
    (a : Alternating E U m) (b : Alternating E V n) :
    map t (wedge B a b) = wedge C (map f a) (map g b) := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_map]
  exact GradedForm.map_wedge_map t B C f g h _ _

lemma wedge_map_left (B : F →L[ℝ] V →L[ℝ] W) (f : U →L[ℝ] F) (C : U →L[ℝ] V →L[ℝ] W)
    (h : ∀ x y, B (f x) y = C x y) (a : Alternating E U m) (b : Alternating E V n) :
    wedge B (map f a) b = wedge C a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_map]
  exact GradedForm.wedge_map_left B f C h _ _

lemma wedge_map_right (B : U →L[ℝ] F →L[ℝ] W) (f : V →L[ℝ] F) (C : U →L[ℝ] V →L[ℝ] W)
    (h : ∀ x y, B x (f y) = C x y) (a : Alternating E U m) (b : Alternating E V n) :
    wedge B a (map f b) = wedge C a b := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_map]
  exact GradedForm.wedge_map_right B f C h _ _

lemma wedge_assoc (B : F →L[ℝ] W →L[ℝ] H) (C : U →L[ℝ] V →L[ℝ] F)
    (D : U →L[ℝ] G →L[ℝ] H) (J : V →L[ℝ] W →L[ℝ] G)
    (h : ∀ x y z, B (C x y) z = D x (J y z))
    (a : Alternating E U m) (b : Alternating E V n) (c : Alternating E W k) :
    wedge B (wedge C a b) c = castDegree (Nat.add_assoc m n k).symm (wedge D a (wedge J b c)) := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_castDegree]
  exact GradedForm.wedge_assoc B C D J h _ _ _

lemma wedge_comm (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    wedge B a b = (-1:ℝ)^(m*n) • castDegree (Nat.add_comm n m) (wedge B.flip b a) := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_smul, toGraded_castDegree]
  exact GradedForm.wedge_comm ..

lemma wedge_deg0_left (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 0) (b : Alternating E V n) :
    wedge B a b = castDegree (Nat.zero_add n).symm (map (B (Alternating.to0 a)) b) := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_castDegree, toGraded_map]
  exact GradedForm.wedge_deg0_left ..

lemma wedge_deg0_right (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V 0) :
    wedge B a b = map (B.flip (Alternating.to0 b)) a := by
  apply ext_toGraded
  simp only [toGraded_wedge, toGraded_map]
  exact GradedForm.wedge_deg0_right ..

lemma wedge_castDegree_left (B : U →L[ℝ] V →L[ℝ] W) (h : k = m) (a : Alternating E U k)
    (b : Alternating E V n) :
    wedge B (castDegree h a) b = castDegree (congrArg (· + n) h) (wedge B a b) := by subst h; rfl

lemma wedge_castDegree_right (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (h : k = n)
    (b : Alternating E V k) :
    wedge B a (castDegree h b) = castDegree (congrArg (m + ·) h) (wedge B a b) := by subst h; rfl

lemma contract_wedge (x : E) (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U (m+1))
    (b : Alternating E V (n+1)) :
    contract x (wedge B a b :) =
      castDegree (Nat.succ_add m n).symm (wedge B (contract x a) b) +
      (-1:ℝ)^(m+1) • wedge B a (contract x b) := by
  apply ext_toGraded
  simp only [toGraded_contract, toGraded_wedge, toGraded_add, toGraded_castDegree, toGraded_smul, GradedForm.contract_wedge,
    GradedForm.parity_mix, GradedForm.wedge_smul_left]

lemma to0_wedge (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 0) (b : Alternating E V 0) :
    to0 (wedge B a b) = B (to0 a) (to0 b) := by
  rw [wedge_deg0_right, to0_map, ContinuousLinearMap.flip_apply]

lemma wedge_one_one (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 1) (b : Alternating E V 1)
    (v : Fin 2 → E) :
    wedge B a b v =
      B (to1 a (v 0)) (to1 b (v 1)) - B (to1 a (v 1)) (to1 b (v 0)) := by
  rw [apply_eq_contract (wedge B a b), apply_eq_to1, contract_wedge, wedge_deg0_left, wedge_deg0_right,
    castDegree_rfl, castDegree_rfl, to0_contract, to0_contract, to1_add, to1_smul, to1_map, to1_map]
  simp [sub_eq_add_neg]

lemma norm_toGraded_le (a : Alternating E V n) (k : ℕ) : ‖toGraded a k‖ ≤ ‖a‖ := by
  by_cases h : k = n
  · subst h; rw [toGraded_same]
  · rw [toGraded_ne _ h, norm_zero]
    exact norm_nonneg _

lemma norm_wedge_le (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    ‖wedge B a b‖ ≤ 2^(m+n) * ‖B‖ * ‖a‖ * ‖b‖ :=
  GradedForm.norm_wedge_le B (toGraded a) (toGraded b)
    (fun i _ => norm_toGraded_le a i) (fun i _ => norm_toGraded_le b i)

/-! ### Continuous linear versions -/

/-- Wedge onto a fixed first factor. -/
@[expose] def wedgeInRight (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) :
    Alternating E V n →L[ℝ] Alternating E W (m+n) :=
  LinearMap.mkContinuous
    { toFun := wedge B a
      map_add' := wedge_add_right B a
      map_smul' := wedge_smul_right B a }
    _ (norm_wedge_le B a)

/-- Wedge both factors. -/
@[expose] def wedgeL (B : U →L[ℝ] V →L[ℝ] W) :
    Alternating E U m →L[ℝ] Alternating E V n →L[ℝ] Alternating E W (m+n) :=
  LinearMap.mkContinuous
    { toFun := wedgeInRight B
      map_add' := fun a a' => ContinuousLinearMap.ext (wedge_add_left B a a')
      map_smul' := fun c a => ContinuousLinearMap.ext (wedge_smul_left B c a) }
    (2^(m+n) * ‖B‖) (fun a =>
      (wedgeInRight B a).opNorm_le_bound (by positivity) (norm_wedge_le B a))

lemma norm_wedgeL_le (B : U →L[ℝ] V →L[ℝ] W) :
    ‖wedgeL (E := E) (m := m) (n := n) B‖ ≤ 2^(m+n) * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact norm_wedge_le B a

/-- The wedge pairing also varies linearly and continuously with the coefficient pairing. -/
@[expose] def wedgeLL :
    (U →L[ℝ] V →L[ℝ] W) →L[ℝ] Alternating E U m →L[ℝ] Alternating E V n →L[ℝ] Alternating E W (m+n) :=
  LinearMap.mkContinuous
    { toFun := wedgeL
      map_add' := by
        intro B B'; ext1 a; ext1 b
        exact wedge_add_coeff B B' a b
      map_smul' := by
        intro c B; ext1 a; ext1 b
        exact wedge_smul_coeff c B a b }
    _ norm_wedgeL_le

/-- Wedge onto a fixed second factor. -/
@[expose] def wedgeInLeft (B : U →L[ℝ] V →L[ℝ] W) (b : Alternating E V n) :
    Alternating E U m →L[ℝ] Alternating E W (m+n) :=
  (wedgeL (E := E) (m := m) (n := n) B).flip b

variable (B : U →L[ℝ] V →L[ℝ] W)

@[simp] lemma wedgeInRight_apply (a : Alternating E U m) (b : Alternating E V n) :
    wedgeInRight B a b = wedge B a b := rfl

@[simp] lemma wedgeInLeft_apply (b : Alternating E V n) (a : Alternating E U m) :
    wedgeInLeft B b a = wedge B a b := rfl

@[simp] lemma wedgeL_apply (a : Alternating E U m) (b : Alternating E V n) :
    wedgeL B a b = wedge B a b := rfl

@[simp] lemma wedgeLL_apply : wedgeLL B = wedgeL (E := E) (m := m) (n := n) B := rfl

lemma wedge_sum_coeff {ι : Type*} (s : Finset ι) (B : ι → U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m)
    (b : Alternating E V n) :
    wedge (∑ i ∈ s, B i) a b = ∑ i ∈ s, wedge (B i) a b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s h ih => rw [Finset.sum_cons, Finset.sum_cons, wedge_add_coeff, ih]

lemma wedge_sum_left (B : U →L[ℝ] V →L[ℝ] W) {ι : Type*} (s : Finset ι) (a : ι → Alternating E U m)
    (b : Alternating E V n) :
    wedge B (∑ i ∈ s, a i) b = ∑ i ∈ s, wedge B (a i) b :=
  map_sum (wedgeInLeft B b) a s

lemma wedge_sum_right (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m)
    {ι : Type*} (s : Finset ι) (b : ι → Alternating E V n) :
    wedge B a (∑ i ∈ s, b i) = ∑ i ∈ s, wedge B a (b i) :=
  map_sum (wedgeInRight B a) b s

end Alternating

end Yamabe.Manifolds

end

end

end OAI
