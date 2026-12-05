module

public import OAI.Yamabe.Manifolds.Alternating.Wedge

namespace OAI

/-!
# Scalar exterior product
-/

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

local notation "ρ" => ContinuousLinearMap.lsmul ℝ ℝ

@[simp] lemma scalarWedge_zero_left (b : Alternating E V n) :
    scalarWedge (0 : Alternating E ℝ m) b = 0 :=
  wedge_zero_left ρ b

@[simp] lemma scalarWedge_add_left (a a' : Alternating E ℝ m) (b : Alternating E V n) :
    scalarWedge (a + a') b = scalarWedge a b + scalarWedge a' b :=
  wedge_add_left ρ a a' b

@[simp] lemma scalarWedge_neg_left (a : Alternating E ℝ m) (b : Alternating E V n) :
    scalarWedge (-a) b = -scalarWedge a b :=
  wedge_neg_left ρ a b

@[simp] lemma scalarWedge_sub_left (a a' : Alternating E ℝ m) (b : Alternating E V n) :
    scalarWedge (a - a') b = scalarWedge a b - scalarWedge a' b :=
  wedge_sub_left ρ a a' b

@[simp] lemma scalarWedge_smul_left (c : ℝ) (a : Alternating E ℝ m) (b : Alternating E V n) :
    scalarWedge (c • a) b = c • scalarWedge a b :=
  wedge_smul_left ρ c a b

lemma scalarWedge_sum_left {ι : Type*} (s : Finset ι) (a : ι → Alternating E ℝ m)
    (b : Alternating E V n) :
    scalarWedge (∑ i ∈ s, a i) b = ∑ i ∈ s, scalarWedge (a i) b :=
  wedge_sum_left ρ s a b

@[simp] lemma scalarWedge_zero_right (a : Alternating E ℝ m) :
    scalarWedge a (0 : Alternating E V n) = 0 :=
  wedge_zero_right ρ a

@[simp] lemma scalarWedge_add_right (a : Alternating E ℝ m) (b b' : Alternating E V n) :
    scalarWedge a (b + b') = scalarWedge a b + scalarWedge a b' :=
  wedge_add_right ρ a b b'

@[simp] lemma scalarWedge_neg_right (a : Alternating E ℝ m) (b : Alternating E V n) :
    scalarWedge a (-b) = -scalarWedge a b :=
  wedge_neg_right ρ a b

@[simp] lemma scalarWedge_sub_right (a : Alternating E ℝ m) (b b' : Alternating E V n) :
    scalarWedge a (b - b') = scalarWedge a b - scalarWedge a b' :=
  wedge_sub_right ρ a b b'

@[simp] lemma scalarWedge_smul_right (a : Alternating E ℝ m) (c : ℝ) (b : Alternating E V n) :
    scalarWedge a (c • b) = c • scalarWedge a b :=
  wedge_smul_right ρ a c b

lemma scalarWedge_sum_right (a : Alternating E ℝ m) {ι : Type*} (s : Finset ι)
    (b : ι → Alternating E V n) :
    scalarWedge a (∑ i ∈ s, b i) = ∑ i ∈ s, scalarWedge a (b i) :=
  wedge_sum_right ρ a s b

variable {k : ℕ}

lemma pull_scalarWedge (f : E →L[ℝ] F) (a : Alternating F ℝ m) (b : Alternating F V n) :
    pull f (scalarWedge a b) = scalarWedge (pull f a) (pull f b) :=
  pull_wedge f ρ a b

lemma map_scalarWedge (f : V →L[ℝ] W) (a : Alternating E ℝ m) (b : Alternating E V n) :
    map f (scalarWedge a b) = scalarWedge a (map f b) :=
  map_wedge_map f ρ ρ 1 f (map_smul f) a b

lemma scalarWedge_comm (a : Alternating E ℝ m) (b : Alternating E ℝ n) :
    scalarWedge a b = (-1:ℝ)^(m*n) • castDegree (Nat.add_comm n m) (scalarWedge b a) := by
  have h : (ρ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = ρ := by
    exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => mul_comm y x
  rw [scalarWedge, wedge_comm, h]
  rfl

lemma scalarWedge_assoc (a : Alternating E ℝ m) (b : Alternating E ℝ n) (c : Alternating E V k) :
    scalarWedge (scalarWedge a b) c =
      castDegree (Nat.add_assoc m n k).symm (scalarWedge a (scalarWedge b c)) :=
  wedge_assoc ρ ρ ρ ρ (fun x y z => mul_smul x y z) a b c

lemma scalarWedge_deg0_left (a : Alternating E ℝ 0) (b : Alternating E V n) :
    scalarWedge a b = castDegree (Nat.zero_add n).symm (to0 a • b) :=
  wedge_deg0_left ρ a b

lemma scalarWedge_deg0_right_apply (a : Alternating E ℝ m) (b : Alternating E V 0) (v : Fin m → E) :
    scalarWedge a b v = a v • to0 b := by
  rw [scalarWedge, wedge_deg0_right]
  rfl

lemma scalarWedge_deg0_right (a : Alternating E ℝ m) (b : Alternating E ℝ 0) :
    scalarWedge a b = to0 b • a := by
  ext v
  rw [scalarWedge_deg0_right_apply]
  exact mul_comm _ _

lemma contract_scalarWedge (x : E) (a : Alternating E ℝ (m+1)) (b : Alternating E V (n+1)) :
    contract x (scalarWedge a b :) =
      castDegree (Nat.succ_add m n).symm (scalarWedge (contract x a) b) +
      (-1:ℝ)^(m+1) • scalarWedge a (contract x b) :=
  contract_wedge x ρ a b

lemma scalarWedge_one_one (a : Alternating E ℝ 1) (b : Alternating E V 1) (v : Fin 2 → E) :
    scalarWedge a b v =
      to1 a (v 0) • to1 b (v 1) - to1 a (v 1) • to1 b (v 0) :=
  wedge_one_one ρ a b v

@[expose] def scalarWedgeL : Alternating E ℝ m →L[ℝ] Alternating E V n →L[ℝ] Alternating E V (m+n) := wedgeL ρ

@[simp] lemma scalarWedgeL_apply (a : Alternating E ℝ m) (b : Alternating E V n) :
    scalarWedgeL a b = scalarWedge a b := rfl

lemma norm_scalarWedgeL_le : ‖scalarWedgeL (E := E) (V := V) (m := m) (n := n)‖ ≤ 2^(m+n) := by
  unfold scalarWedgeL
  exact (norm_wedgeL_le _).trans (mul_le_of_le_one_right (by positivity)
    ContinuousLinearMap.opNorm_lsmul_le)

lemma norm_scalarWedge_le (a : Alternating E ℝ m) (b : Alternating E V n) :
    ‖scalarWedge a b‖ ≤ 2^(m+n) * ‖a‖ * ‖b‖ := by
  refine ((scalarWedgeL (E := E) (V := V) (m := m) (n := n)).le_opNorm₂ a b).trans ?_
  gcongr
  exact norm_scalarWedgeL_le

lemma scalarWedge_castDegree_left (h : k = m) (a : Alternating E ℝ k) (b : Alternating E V n) :
    scalarWedge (castDegree h a) b = castDegree (congrArg (· + n) h) (scalarWedge a b) := by subst h; rfl

lemma scalarWedge_castDegree_right (a : Alternating E ℝ m) (h : k = n) (b : Alternating E V k) :
    scalarWedge a (castDegree h b) = castDegree (congrArg (m + ·) h) (scalarWedge a b) := by subst h; rfl

lemma wedge_scalarWedge_left (B : U →L[ℝ] V →L[ℝ] W)
    (a : Alternating E ℝ m) (b : Alternating E U n) (c : Alternating E V k) :
    wedge B (scalarWedge a b) c =
      castDegree (Nat.add_assoc m n k).symm (scalarWedge a (wedge B b c)) :=
  wedge_assoc B ρ ρ B (by simp) a b c

lemma wedge_scalarWedge_right (B : U →L[ℝ] V →L[ℝ] W)
    (a : Alternating E U m) (b : Alternating E ℝ n) (c : Alternating E V k) :
    wedge B a (scalarWedge b c) =
      (-1:ℝ)^(m*n) • castDegree (Nat.add_left_comm n m k) (scalarWedge b (wedge B a c)) := by
  rw [wedge_comm B a (scalarWedge b c), wedge_scalarWedge_left, castDegree_castDegree, wedge_comm B a c,
    scalarWedge_smul_right, scalarWedge_castDegree_right, castDegree_smul, castDegree_castDegree, smul_smul,
    ← pow_add, ← Nat.mul_add]

lemma scalarWedge_self_odd (a : Alternating E ℝ m) (h : Odd m) : scalarWedge a a = 0 := by
  have h' := scalarWedge_comm a a
  rw [castDegree_rfl, (h.mul h).neg_one_pow, neg_one_smul] at h'
  apply (smul_eq_zero.mp (show (2:ℝ) • scalarWedge a a = 0 from ?_)).resolve_left (by norm_num)
  rw [two_smul]
  exact eq_neg_iff_add_eq_zero.mp h'

end Yamabe.Manifolds.Alternating

end

end

end OAI
