module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Loop
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof


namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open CompositeHeights OAI.Analysis.BlockShear Matrix Real Equiv
open scoped Matrix.Norms.L2Operator

section

variable {E : Type*} [SeminormedRing E]

private structure Fine (d D : ℝ) (a a' : E) : Prop where
  nonneg : 0 ≤ D
  left : ‖a‖ ≤ exp D
  right : ‖a'‖ ≤ exp D
  err : ‖a - a'‖ ≤ exp (D - d)

namespace Fine

variable {d D D' : ℝ} {a a' b b' : E}

private lemma mono (h : Fine d D a a') (le : D ≤ D') : Fine d D' a a' :=
  ⟨h.nonneg.trans le, h.left.trans (exp_le_exp.mpr le), h.right.trans (exp_le_exp.mpr le),
    h.err.trans (exp_le_exp.mpr (by gcongr))⟩

private lemma same (h : ‖a‖ ≤ exp D) (hn : 0 ≤ D) : Fine d D a a :=
  ⟨hn,h,h,by simp; positivity⟩

private lemma mul (h : Fine d D a a') (k : Fine d D' b b') :
    Fine d (D+D'+1) (a*b) (a'*b') := by
  have prod {x y : E} (hx : ‖x‖ ≤ exp D) (hy : ‖y‖ ≤ exp D') :
      ‖x*y‖ ≤ exp (D+D'+1) := by
    grw [norm_mul_le, hx, hy, ← exp_add]
    gcongr 1
    linarith
  refine ⟨add_nonneg (add_nonneg h.nonneg k.nonneg) zero_le_one,
    prod h.left k.left, prod h.right k.right, ?_⟩
  rw [show a*b - a'*b' = a * (b - b') + (a - a') * b' by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]]
  grw [norm_add_le, norm_mul_le, h.left, k.err, norm_mul_le, h.err, k.right,
    ← exp_add, ← exp_add]
  rw [← add_sub_assoc, sub_add_eq_add_sub, ← two_mul, add_sub_right_comm (D + D'), exp_add _ 1,
    mul_comm _ (exp 1)]
  gcongr
  linarith [add_one_le_exp (1:ℝ)]

end Fine
end

variable {d D : ℝ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

namespace Fine

variable {a a' b b' : Matrix X X ℂ}

private lemma both (h : Fine d D a a') :
    Fine d (D+2) (shearStep a).val (shearStep a').val ∧
    Fine d (D+2) ((shearStep a)⁻¹).val ((shearStep a')⁻¹).val := by
  have p : 2+exp D ≤ exp (D+2) := by
    rw [exp_add]
    nlinarith [add_one_le_exp (2:ℝ), one_le_exp_iff.mpr h.nonneg]
  have r := (add_le_add le_rfl h.right).trans p
  have l := (add_le_add le_rfl h.left).trans p
  have e : ‖a-a'‖ ≤ exp (D+2-d) := h.err.trans (exp_le_exp.mpr (by linarith))
  have s : 0 ≤ D+2 := add_nonneg h.nonneg (by norm_num)
  exact ⟨⟨s, (OAI.Analysis.BlockShear.norm_shearStep _).trans l, (OAI.Analysis.BlockShear.norm_shearStep _).trans r, (OAI.Analysis.BlockShear.shearStep_sub ..).trans e⟩,
    ⟨s, (OAI.Analysis.BlockShear.norm_shearStep_inv _).trans l, (OAI.Analysis.BlockShear.norm_shearStep_inv _).trans r,
      (OAI.Analysis.BlockShear.shearStep_inv_sub ..).trans e⟩⟩

private lemma thrice (h : Fine d D a a') (k : Fine d D b b') :
    Fine d (3*D+8) (triple a b).val (triple a' b').val ∧
    Fine d (3*D+8) ((triple a b)⁻¹).val ((triple a' b')⁻¹).val := by
  constructor
  · rw [OAI.Analysis.BlockShear.triple_factor,OAI.Analysis.BlockShear.triple_factor]
    exact ((h.both.1.mul k.both.1).mul h.both.1).mono (by linarith)
  · rw [OAI.Analysis.BlockShear.triple_factor_inv,OAI.Analysis.BlockShear.triple_factor_inv]
    exact (h.both.2.mul (k.both.2.mul h.both.2)).mono (by linarith)

private lemma swap (h : Fine d D a a') (e : X ≃ Y) :
    Fine d D (a.reindex e e) (a'.reindex e e) :=
  ⟨h.nonneg,
    by rw [l2_opNorm_reindex]; exact h.left,
    by rw [l2_opNorm_reindex]; exact h.right,
    (l2_opNorm_reindex e e (a-a')).le.trans h.err⟩

private lemma twice {a a' b b' : Matrix (X × Y) (X × Y) ℂ}
    (h : Fine d D a a') (k : Fine d D b b') :
    Fine d (3*D+8) (double a b).val (double a' b').val ∧
    Fine d (3*D+8) ((double a b)⁻¹).val ((double a' b')⁻¹).val := by
  simp only [double_val_triple, double_inv_triple]
  exact ⟨(h.thrice k).1.swap _, (h.thrice k).2.swap _⟩

end Fine

variable {l : ℕ}

private lemma Loud.bound {a : Matrix X X ℂ} (h : Loud d l a) (hd : 0 ≤ d) :
    ‖a‖ ≤ exp (l*d) := by
  unfold Loud at h
  generalize () = x at h
  let y := ()
  change Trail _ _ x y a at h
  clear_value y
  induction h with
  | refl => exact l2_opNorm_one_le.trans (one_le_exp (by positivity))
  | tail _ hb ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul hb ih (norm_nonneg _) (exp_pos _).le)

private lemma log_est_aux [Nonempty X] (u : (Matrix X X ℂ)ˣ)
    (h : ‖u.val‖ ≤ exp D) (h' : ‖(u⁻¹).val‖ ≤ exp D) :
    |log ‖u.val‖| ≤ D := by
  have low : exp (-D) ≤ ‖u.val‖ := by
    rw [exp_neg, inv_le_iff_one_le_mul₀' (exp_pos _), mul_comm]
    calc
      _ = ‖u.val * (u⁻¹).val‖ := by simp
      _ ≤ _ := (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left h' (norm_nonneg _))
  exact abs_le.mpr ⟨(le_log_iff_exp_le ((exp_pos _).trans_le low)).mpr low,
    (log_le_iff_le_exp ((exp_pos _).trans_le low)).mpr h⟩

private lemma log_est (u : (Matrix X X ℂ)ˣ) (nn : 0 ≤ D)
    (h : ‖u.val‖ ≤ exp D) (h' : ‖(u⁻¹).val‖ ≤ exp D) :
    |log ‖u.val‖| ≤ D ∧ |log ‖(u⁻¹).val‖| ≤ D := by
  cases isEmpty_or_nonempty X with
  | inl _ =>
    rw [Subsingleton.elim u.val 0, Subsingleton.elim (u⁻¹).val 0]
    simpa using nn
  | inr _ =>
    exact ⟨log_est_aux u h h', log_est_aux _ h' (by rwa [inv_inv])⟩

public theorem loopGrowth : LoopGrowth := by
  intro l
  refine ⟨3*l+8, by positivity, ?_⟩
  intro X Y _ _ _ _ d hd a b ha hb
  have fa := Fine.same (d := 0) (ha.bound hd) (by positivity)
  have pair := fa.twice (Fine.same (hb.bound hd) (by positivity))
  have le : 3 * (l*d) + 8 ≤ (3*l+8)*(d+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  exact log_est _ (by positivity) (pair.1.mono le).left (pair.2.mono le).left

variable {a : Matrix X X ℂ} {p q : Perm X} {K : ℝ}

private lemma plus (h : ‖a - p.pmat ℂ‖ ≤ D) : ‖a‖ ≤ D + 1 :=
  (norm_le_norm_sub_add a _).trans (add_le_add h (norm_pmat_le _))

private lemma Click.fine (h : Click K d p q a) (hK : 0 ≤ K) (hd : 0 ≤ d) :
    Fine d K a ((q*p⁻¹).pmat ℂ) := by
  have h' : ‖a - (q*p⁻¹).pmat ℂ‖ ≤ K :=
    h.trans (mul_le_of_le_one_right hK (exp_le_one_iff.mpr (neg_nonpos.mpr hd)))
  refine ⟨hK, (plus h').trans (add_one_le_exp _),
    (norm_pmat_le _).trans (one_le_exp hK), ?_⟩
  rw [sub_eq_add_neg K, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp K]) (exp_pos _).le)

private lemma tracking (h : Trail (Click K d) l p q a) (hK : 0 ≤ K) (hd : 0 ≤ d) :
    Fine d (l*(K+1)) a ((q*p⁻¹).pmat ℂ) := by
  induction h with
  | refl =>
    rw [mul_inv_cancel,pmat_one]
    exact Fine.same (l2_opNorm_one_le.trans (one_le_exp (by positivity))) (by positivity)
  | tail _ h ih =>
    have t := (h.fine hK hd).mul ih
    rw [← pmat_mul_perm, mul_assoc, inv_mul_cancel_left] at t
    push_cast
    exact t.mono (by linarith)

omit [Fintype X] [Fintype Y] in
private lemma split_pmat (p : Perm (X × Y)) :
    (bidir p).pmat ℂ = stack (p.pmat ℂ) 0 0 ((p⁻¹).pmat ℂ) := by
  ext ⟨x,b,y⟩ ⟨x',b',y'⟩
  cases b <;> cases b' <;> simp [stack, pmat_apply', bidir, Prod.ext_iff]

public theorem loopError : LoopError := by
  intro K hK l
  refine ⟨exp (3*(l*(K+1))+8), exp_pos _, ?_⟩
  intro X Y _ _ _ _ d hd p a b ha hb
  have pair := (tracking ha hK hd).twice (tracking hb hK hd)
  simp only [inv_one,mul_one] at pair
  have lr : p.pmat ℂ * (p⁻¹).pmat ℂ = 1 := pmat_mul_symm p
  have rl : (p⁻¹).pmat ℂ * p.pmat ℂ = 1 := pmat_symm_mul p
  have inv : (bidir p)⁻¹ = bidir (p⁻¹) := by
    ext ⟨x,b,y⟩ <;> cases b <;> simp [bidir]
  have e := pair.1.err
  have e' := pair.2.err
  rw [double_exact _ _ lr rl, ← split_pmat] at e
  have i := split_pmat (p⁻¹)
  rw [inv_inv, ← inv] at i
  rw [double_inv_exact _ _ lr rl, ← i] at e'
  rw [← exp_add, ← sub_eq_add_neg]
  exact ⟨e, e', log_est _ (exp_pos _).le ((plus e).trans (add_one_le_exp _))
    ((plus e').trans (add_one_le_exp _))⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
