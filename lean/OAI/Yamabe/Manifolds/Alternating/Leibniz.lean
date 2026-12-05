module

public import OAI.Yamabe.Manifolds.Alternating.Wedge
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

namespace OAI

/-!
# Algebraic Leibniz identity

We extend alternatize-uncurry (the algebraic operation after taking the total
derivative to form d) to mixed forms, as a relation IsAlternatingUncurry. This is convenient
both to avoid dependent casts, and not to need a notion of regularity over
mixed forms.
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

@[expose] def alternatingUncurry (f : E → GradedForm E V) : (n : ℕ) → (Fin n → E) → V
  | 0, _ => 0
  | n+1, v => ∑ i : Fin (n+1), (-1 : ℝ)^i.val • f (v i) n (i.removeNth v)

/-- `a` equals the alternatized uncurry of `f`. -/
@[expose] def IsAlternatingUncurry (f : E → GradedForm E V) (a : GradedForm E V) : Prop :=
  ∀ n v, a n v = alternatingUncurry f n v

lemma IsAlternatingUncurry.unique {f : E → GradedForm E V} {a b : GradedForm E V}
    (ha : IsAlternatingUncurry f a) (hb : IsAlternatingUncurry f b) :
    a = b := by
  funext n; ext v
  rw [ha, hb]

lemma alternatingUncurry_add (f g : E → GradedForm E V) (v : Fin n → E) :
    alternatingUncurry (fun x => f x + g x) n v = alternatingUncurry f n v + alternatingUncurry g n v := by
  cases n <;> simp [alternatingUncurry, smul_add, Finset.sum_add_distrib]

private lemma remove_cons {A : Type*} (x : A) (v : Fin (n+1) → A) (i : Fin (n+1)) :
    i.succ.removeNth (Fin.cons x v : Fin (n+2) → A) = Fin.cons x (i.removeNth v) := by
  funext j
  cases j using Fin.cases <;> simp [Fin.removeNth]

lemma alternatingUncurry_cons (f : E → GradedForm E V) (x : E) (v : Fin n → E) :
    alternatingUncurry f (n+1) (Fin.cons x v) =
      f x n v - alternatingUncurry (fun y => contract x (f y)) n v := by
  cases n with
  | zero => simp [alternatingUncurry]
  | succ n =>
    rw [alternatingUncurry, alternatingUncurry, Fin.sum_univ_succ]
    simp [remove_cons, pow_succ, sub_eq_add_neg]

lemma IsAlternatingUncurry.contract_rule {f : E → GradedForm E V} {a : GradedForm E V}
    (ha : IsAlternatingUncurry f a) (x : E) :
    IsAlternatingUncurry (fun y => contract x (f y)) (f x - contract x a) := by
  intro n v
  rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, contract_eval, ha, alternatingUncurry_cons,
    sub_sub_cancel]

lemma IsAlternatingUncurry.parity_rule {f : E → GradedForm E V} {a : GradedForm E V}
    (ha : IsAlternatingUncurry f a) :
    IsAlternatingUncurry (fun y => parity (f y)) (-parity a) := by
  intro n v
  rw [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, parity_eval, ha]
  cases n with
  | zero => simp [alternatingUncurry]
  | succ n =>
    simp [alternatingUncurry, pow_succ, Finset.smul_sum, smul_comm ((-1:ℝ)^n)]

lemma IsAlternatingUncurry.wedge_left {f : E → GradedForm E U} {a : GradedForm E U}
    (ha : IsAlternatingUncurry f a)
    (B : U →L[ℝ] V →L[ℝ] W) (b : GradedForm E V) :
    IsAlternatingUncurry (fun x => wedge B (f x) b) (wedge B a b) := by
  intro n
  induction n generalizing f a b with
  | zero =>
    intro v
    rw [wedge_zero_eval, ha, alternatingUncurry, alternatingUncurry, map_zero]
    rfl
  | succ n ih =>
    intro w
    rw [← Fin.cons_self_tail w]
    generalize w 0 = x, Fin.tail w = v
    rw [alternatingUncurry_cons, ← contract_eval, contract_wedge]
    simp only [contract_wedge]
    rw [alternatingUncurry_add, ← ih (ha.contract_rule x), ← ih ha.parity_rule,
      wedge_sub_left, wedge_neg_left]
    simp [sub_eq_add_neg]
    abel

lemma IsAlternatingUncurry.wedge_right {f : E → GradedForm E V} {b : GradedForm E V}
    (hb : IsAlternatingUncurry f b)
    (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) :
    IsAlternatingUncurry (fun x => wedge B a (f x)) (wedge B (parity a) b) := by
  intro n
  induction n generalizing f a b with
  | zero =>
    intro v
    rw [wedge_zero_eval, hb, alternatingUncurry, alternatingUncurry, map_zero]
  | succ n ih =>
    intro w
    rw [← Fin.cons_self_tail w]
    generalize w 0 = x, Fin.tail w = v
    rw [alternatingUncurry_cons, ← contract_eval, contract_wedge]
    simp only [contract_wedge]
    rw [alternatingUncurry_add, ← ih hb, ← ih (hb.contract_rule x),
      contract_parity, wedge_neg_left, parity_parity, wedge_sub_right]
    simp [sub_eq_add_neg]
    abel

end GradedForm

namespace Alternating

open ContinuousAlternatingMap
local notation "AU" => ContinuousAlternatingMap.alternatizeUncurryFin

lemma alternatingUncurry_apply (f : E →L[ℝ] Alternating E V n) (v : Fin (n+1) → E) :
    AU f v = ∑ i : Fin (n+1), (-1 : ℝ)^i.val • f (v i) (i.removeNth v) := by
  rw [alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

lemma isAlternatingUncurry (f : E →L[ℝ] Alternating E V n) :
    GradedForm.IsAlternatingUncurry (fun x => toGraded (f x)) (toGraded (AU f)) := by
  intro k v
  cases k with
  | zero =>
    rw [toGraded_ne _ (Ne.symm (Nat.succ_ne_zero _)), GradedForm.alternatingUncurry]
    rfl
  | succ k =>
    rw [GradedForm.alternatingUncurry]
    by_cases h : k = n
    · subst h; simp only [toGraded_same, alternatingUncurry_apply]
    · rw [toGraded_ne _ (mt Nat.succ.inj h)]
      simp [toGraded_ne _ h]

/-- AU of the product term from differentiating the first factor. -/
lemma alternatingUncurry_wedge_left (B : U →L[ℝ] V →L[ℝ] W) (f : E →L[ℝ] Alternating E U m)
    (b : Alternating E V n) :
    AU ((wedgeL (E := E) (m := m) (n := n) B).flip b ∘L f) =
      castDegree (Nat.succ_add m n) (wedge B (AU f) b) := by
  apply ext_toGraded
  rw [toGraded_castDegree, toGraded_wedge]
  apply (isAlternatingUncurry _).unique
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    wedgeL_apply, toGraded_wedge]
  exact (isAlternatingUncurry f).wedge_left B (toGraded b)

lemma alternatingUncurry_wedge_right (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m)
    (f : E →L[ℝ] Alternating E V n) :
    AU (wedgeL (m := m) (n := n) B a ∘L f) = (-1:ℝ)^m • wedge B a (AU f) := by
  apply ext_toGraded
  rw [toGraded_smul, toGraded_wedge]
  apply (isAlternatingUncurry _).unique
  simp only [ContinuousLinearMap.comp_apply, wedgeL_apply, toGraded_wedge]
  simpa only [GradedForm.parity_mix, GradedForm.wedge_smul_left] using (isAlternatingUncurry f).wedge_right B (toGraded a)

lemma contract_alternatingUncurry (x : E) (f : E →L[ℝ] Alternating E V (n+1)) :
    contract x (AU f) = f x - AU (contractL x ∘L f) := by
  rw [eq_sub_iff_add_eq, add_comm (contract x (AU f)), ← eq_sub_iff_add_eq]
  apply ext_toGraded
  rw [toGraded_sub, toGraded_contract]
  apply (isAlternatingUncurry _).unique
  simp only [ContinuousLinearMap.comp_apply, contractL_apply, toGraded_contract]
  exact (isAlternatingUncurry f).contract_rule x

lemma contract_alternatingUncurry_zero (x : E) (f : E →L[ℝ] Alternating E V 0) : contract x
    (AU f) = f x := by
  ext v; simp [alternatingUncurry_apply]

lemma alternatingUncurry_equiv0 (f : E →L[ℝ] V) :
    AU ((equiv0 (E := E) (V := V)).toContinuousLinearEquiv.toContinuousLinearMap ∘L f) = of1 f :=
  alternatizeUncurryFin_constOfIsEmptyLIE_comp f

lemma wedge_one_left (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 1) (b : Alternating E V n) :
    wedge B a b = castDegree (Nat.add_comm n 1)
      (AU ((mapL (E := E) (U := V) (V := W) (n := n)).flip b ∘L B ∘L to1 a)) := by
  let f := (equiv0 (E := E) (V := U)).toContinuousLinearEquiv.toContinuousLinearMap ∘L to1 a
  have h := (isAlternatingUncurry f).wedge_left B (toGraded b)
  rw [show AU f = a from (alternatingUncurry_equiv0 _).trans (of1_to1 _)] at h
  apply ext_toGraded
  rw [toGraded_wedge, toGraded_castDegree]
  symm; apply (isAlternatingUncurry _).unique
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, mapL_apply, toGraded_map]
  simp only [GradedForm.wedge_deg0_left] at h
  exact h

lemma alternatingUncurry_map (A : E →L[ℝ] U →L[ℝ] V) (a : Alternating E U n) :
    AU ((mapL (E := E) (U := U) (V := V) (n := n)).flip a ∘L A) =
      castDegree (Nat.add_comm 1 n) (wedge (ContinuousLinearMap.id ℝ _) (of1 A) a) := by
  rw [wedge_one_left, castDegree_castDegree, castDegree_rfl, to1_of1]
  rfl

lemma wedge_one_left_apply (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 1) (b : Alternating E V n)
    (v : Fin (n+1) → E) :
    castDegree (Nat.add_comm 1 n) (wedge B a b) v =
      ∑ i : Fin (n+1), (-1:ℝ)^i.val • B (to1 a (v i)) (b (i.removeNth v)) := by
  rw [wedge_one_left, castDegree_castDegree, castDegree_rfl, alternatingUncurry_apply]
  rfl

lemma wedge_one_right_apply (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U n) (b : Alternating E V 1)
    (v : Fin (n+1) → E) :
    wedge B a b v =
      ∑ i : Fin (n+1), (-1:ℝ)^(n+i.val) • B (a (i.removeNth v)) (to1 b (v i)) := by
  rw [wedge_comm, ContinuousAlternatingMap.smul_apply, wedge_one_left_apply,
    Finset.smul_sum]
  simp only [Nat.mul_one, pow_add, mul_smul, ContinuousLinearMap.flip_apply]

lemma pull_alternatingUncurry (L : E →L[ℝ] F) (f : F →L[ℝ] Alternating F V n) :
    pull L (AU f) = AU (pullL L ∘L f ∘L L) := by
  ext v; rw [pull_apply, alternatingUncurry_apply, alternatingUncurry_apply]; rfl

lemma map_alternatingUncurry (g : U →L[ℝ] V) (f : E →L[ℝ] Alternating E U n) :
    map g (AU f) = AU (mapL g ∘L f) := by
  ext v
  rw [map_apply, alternatingUncurry_apply, alternatingUncurry_apply, _root_.map_sum]
  simp

end Alternating

end Yamabe.Manifolds

end

end

end OAI
