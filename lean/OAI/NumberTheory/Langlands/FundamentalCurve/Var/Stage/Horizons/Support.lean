module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.Flying
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Velocity

/-!
# Carrier support from sector slopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons

open scoped Ac

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] [Measured C]
variable [Abel N] [Measured N] [LengthComplete C]
variable {S : Stage M N C} (H : S.Horizons) (hl : S.Laws)
variable {σ : Type} [Fintype σ] {w : Ctx Noise} {E : N}
variable {r : Roster w E σ} {Z : C} (s : S.CutIn r Z)
variable {h : M.Probe w.pos → S.Deg w E} (hh : ∀ x, H.Here x (h x))

lemma kite_laws : (H.kite hl s hh).Laws where
  e_sym X Y := by simp [kite, euler, M.cost_comm]
  e_add X Y Z := by simp [kite, euler, M.cost_add, mul_add, Finset.sum_add_distrib]
  e_smul X Y t := by
    simp only [kite, euler, M.cost_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  herm hU := hl.herm hU
  bot := by simpa [kite] using hl.regular_bot w E
  top := by simpa [kite, Mor.push_top, s.range] using hl.regular_carrier r
  agree x _ hU := H.agree (hh x) hU
  closed {Y} hy := by
    obtain ⟨D, he⟩ := hl.model (w := w) (E := E) hy
    have hf : D (S.carrier r) ≠ ⊥ := by
      rw [he, extended, ite_eq_left (hl.regular_carrier r)]
      exact EReal.coe_ne_bot _
    refine ⟨s.grade D hf, fun U hU => ?_, fun U hU => ?_⟩
    · change D (s.inc.push U) = _
      dsimp [kite] at hU
      rw [he, extended, ite_eq_left hU]; rfl
    · by_contra hu
      apply hU
      change D (s.inc.push U) = _
      dsimp [kite] at hu
      rw [he, extended, ite_eq_right hu]

include hl in
lemma net_carrier {t : ℝ} {x} {d : S.Deg w E} (hd : H.Here x d)
    (ht : ∀ i, t ≤ M.eval ((r.mat i).mean M) (M.square x)) (U) :
    d.net t U ≤ d.net t (U ⊔ S.carrier r) := by
  classical
  have step (i) (V) : d.net t V ≤ d.net t (V ⊔ S.sector r i) := by
    let b := M.eval ((r.mat i).mean M) (M.square x)
    have e : d.net t (S.sector r i) = ↑(rk (S.sector r i) * (b-t)) := by
      rw [Degree.net, H.agree hd (hl.regular_sector ..), ← EReal.coe_sub,
        Stage.d, hl.g_sector, M.smul_eval, LinearMap.smul_apply, smul_eq_mul,
        mul_sub, mul_comm t]
    have low W (hW : W ≤ S.sector r i) : d.net t W ≤ d.net t (S.sector r i) := by
      apply (EReal.sub_le_sub (H.sector hd r i hW) le_rfl).trans
      rw [← EReal.coe_sub, mul_comm t, ← mul_sub, e, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_right (rk_mono hW) (sub_nonneg.mpr (ht i))
    apply (EReal.addLECancellable_coe (rk (S.sector r i) * (b-t))).add_le_add_iff_right.mp
    rw [← e]
    exact (d.net_supermod ..).trans (add_le_add le_rfl (low _ inf_le_right))
  unfold carrier
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, sup_comm (S.sector ..), ← sup_assoc]
    exact ih.trans (step i _)


lemma kite_bounded {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i x, -(A * ‖x‖^2) ≤ M.eval ((r.mat i).mean M) (M.square x)) :
    (H.kite hl s hh).Bounded A where
  nonneg := hA
  pos x := by
    let D := (H.kite hl s hh).h x
    apply le_antisymm _ (D.profit_nonneg _)
    refine D.profit_le (fun U => ?_)
    apply (D.net_antitone U (mul_nonneg hA (sq_nonneg _))).trans
    dsimp only
    rw [D.net_zero, EReal.coe_zero]
    exact H.semistable (hh x) _
  neg x := by
    let D := (H.kite hl s hh).h x
    rw [← neg_neg (A * ‖x‖^2), neg_neg (-(A * ‖x‖^2)), neg_mul,
      ← sub_eq_add_neg]
    apply le_antisymm _ (D.total_sub_le_profit _)
    refine D.profit_le (fun U => ?_)
    rw [EReal.coe_sub, Degree.coe_total]
    let t := -(A * ‖x‖^2)
    change D.net t U ≤ D.net t ⊤
    have he (V : Sb Z) : D.net t V = (h x).net t (s.inc.push V) := by
      have : rk (s.inc.push V) = rk V := (len C).sb_push_monic s.monic V
      rw [Degree.net, Degree.net, this]
      rfl
    rw [he, he]
    apply (H.net_carrier hl (hh x) (r := r) (fun i => ha i x) _).trans
    rw [← s.range, ← Mor.push_top, ← Mor.push_sup, sup_top_eq]

private lemma finite_bounds {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : σ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i x, -(A * ‖x‖^2) ≤ g i x x := by
  let f i := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap.toLinearMap).comp (g i))
  refine ⟨∑ i, ‖f i‖, Finset.sum_nonneg (fun i _ => norm_nonneg (f i)), fun i x => (abs_le.mp ?_).1⟩
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  apply ((f i).le_opNorm₂ x x).trans
  gcongr
  exact Finset.single_le_sum (f := fun i => ‖f i‖) (by intros; positivity) (Finset.mem_univ i)

lemma kite_bound :
    ∃ A, (H.kite hl s hh).Bounded A ∧
      ∀ i x, -(A * ‖x‖^2) ≤ M.eval ((r.mat i).mean M) (M.square x) := by
  obtain ⟨A,hA,h⟩ := finite_bounds (fun i => M.bill ((r.mat i).mean M))
  exact ⟨A, H.kite_bounded hl s hh hA h, h⟩

lemma kite_room (x) : (H.kite hl s hh).room x = H.pin hl s (hh x) := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons
