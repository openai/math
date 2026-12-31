module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Recovery

/-!
# Charged capacity convergence

`cash` is the limiting charged pressure against raw targets.
`buy` uses clear targets. These converge when computed
arithmetically at any lifts of the targets, provided the
cut is soft. They equal the pressure on any hardy trim.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open scoped Ac
open ArithmeticIntersections Arith Spindle Filter Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y Z : Clear U R}
  {a b : Nozzle D X}

def bare (X : Clear U R) (K : Sb (Dye X)) : Seeds X :=
  ((rawPlan U R).sub_surjective _ K).choose

theorem wrap_bare (X : Clear U R) (K : Sb (Dye X)) :
    wrap X (bare X K) = K :=
  ((rawPlan U R).sub_surjective _ K).choose_spec

def cash (a : Nozzle D X) (t : ℝ) (J : CutTilt (Sb (Dye X))) :=
  limUnder U.f fun i => pay a t i (J.refMap fun K => bare X K i)

def buy (a : Nozzle D X) (t : ℝ) (J : CutTilt (Sb X)) :=
  cash a t (J.refMap (amber U R).toAF.sub)

variable {α : Type} (J : CutTilt α) (f : α → Seeds X)

private lemma tendsto_charge (s : Seeds X) :
    Tendsto (fun i => (J.refMap fun x => f x i).charge (s i)) U.f
      (𝓝 ((J.refMap fun x => wrap X (f x)).charge (wrap X s))) := by
  induction J with
  | nil => exact tendsto_const_nhds
  | cons p J ih =>
    simp only [CutTilt.refMap_cons, CutTilt.charge_cons, gap_eq]
    apply Tendsto.add _ ih
    apply Tendsto.const_mul
    apply Tendsto.sub _ (rank_wrap X _)
    rw [wrap, ← (rawPlan U R).sub_sup]
    exact rank_wrap X _

private lemma tender_lim (a : Nozzle D X) {t' : I → ℝ} {t}
    (ht : Tendsto t' U.f (𝓝 t)) (s : Seeds X) (d : EReal)
    (hl : Tendsto (fun i => a.score i (s i)) U.f (𝓝 d)) :
    Tendsto (fun i => ((purse X i).degree +
        (J.refMap fun x => f x i).charges).reward (a.c i + t' i) (s i))
      U.f (𝓝 (d + ((t * rk (wrap X s) : ℝ) : EReal) +
        ↑(-(J.refMap fun x => wrap X (f x)).charge (wrap X s)))) := by
  have h := add_real (add_real hl (ht.mul (rank_wrap X s))) (tendsto_charge J f s).neg
  refine h.congr fun i => ?_
  rw [Degree.add_charges_reward, (purse X i).degree.reward_shift (a.c i + t' i) (a.c i),
    add_sub_cancel_left, score_eq]

theorem pay_opt (a : Nozzle D X) (t : ℝ) (i : I) (J) :
    let H := (purse X i).degree + CutTilt.charges J
    ∃ s ≤ a.cut i, H.reward (a.c i + t) s = (pay a t i J : EReal) := by
  intro H
  have h := H.topOpt_mem (show ⊥ ≤ a.cut i from bot_le) (a.c i + t)
  exact ⟨_,h.1.2,h.2.trans (H.optVal_bot _ _)⟩

variable [NozzleAPI] [U.CI]

theorem Settles.tendsto_pay (h : Settles a b) {t' : I → ℝ} {t}
    (ht : Tendsto t' U.f (𝓝 t)) :
    Tendsto (fun i => pay a (t' i) i (J.refMap fun x => f x i)) U.f
      (𝓝 ((b.degree + (J.refMap fun x => wrap X (f x)).charges).capacity ⊤ t)) := by
  choose s hs he using fun i => pay_opt a (t' i) i (J.refMap fun x => f x i)
  obtain ⟨d,hd⟩ := compact_lim U (fun i => a.score i (s i))
  have lim := (tender_lim J f a ht s d hd).congr he
  let B := b.degree + (J.refMap fun x => wrap X (f x)).charges
  change Tendsto _ _ (𝓝 (B.capacity ⊤ t))
  rw [← EReal.tendsto_coe]
  refine (show ∀ v, Tendsto _ U.f (𝓝 v) → v = (B.capacity ⊤ t : EReal) → _ from
    fun _ h e => e ▸ h) _ lim ?_
  apply le_antisymm
  · refine le_trans ?_ (B.reward_le_capacity t (show wrap X s ≤ ⊤ from le_top))
    unfold B
    rw [Degree.add_charges_reward, Degree.reward]
    exact add_le_add (add_le_add (h.score_le s (.of_forall hs) hd) le_rfl) le_rfl
  · rw [B.coe_capacity]
    refine iSup_le fun K => iSup_le fun _ => ?_
    obtain ⟨r, hr, rfl, hd'⟩ := h.recover K
    unfold B
    rw [Degree.add_charges_reward, Degree.reward]
    refine le_of_tendsto_of_tendsto (tender_lim J f a ht r _ hd') lim ?_
    filter_upwards [hr] with i hi
    exact Degree.reward_le_capacity _ _ hi

theorem Settles.cash_eq (h : Settles a b) (t : ℝ) (J : CutTilt (Sb (Dye X))) :
    cash a t J = (b.degree + J.charges).capacity ⊤ t := by
  have e : (fun x => wrap X (bare X x)) = id := funext (wrap_bare X)
  simpa only [cash, e, CutTilt.refMap_id] using
    (h.tendsto_pay J (bare X) (tendsto_const_nhds (x := t))).limUnder_eq

theorem Settles.same (h : Settles a b) (t : ℝ) (J : CutTilt (Sb (Dye X))) :
    cash a t J = cash b t J := by
  rw [h.cash_eq, h.hard.settles.cash_eq]

theorem Soft.tendsto_pay (h : Soft a) {t' : I → ℝ} {t}
    (ht : Tendsto t' U.f (𝓝 t)) :
    Tendsto (fun i => pay a (t' i) i (J.refMap fun x => f x i)) U.f
      (𝓝 (cash a t (J.refMap fun x => wrap X (f x)))) := by
  obtain ⟨b,h⟩ := h
  rw [h.cash_eq]
  exact h.tendsto_pay _ _ ht

theorem Soft.tendsto_buy (h : Soft a) (g : α → ∀ i, Sb (X.rep i)) {t' : I → ℝ} {t}
    (ht : Tendsto t' U.f (𝓝 t)) :
    Tendsto (fun i => pay a (t' i) i (J.refMap fun x => R.nGen.sub (g x i))) U.f
      (𝓝 (buy a t (J.refMap fun x => (clearPlan U R).sub X (g x)))) := by
  rw [buy, ← CutTilt.refMap_comp]
  simp only [Function.comp_def, amber_sub]
  exact h.tendsto_pay J (fun x i => R.nGen.sub (g x i)) ht

theorem Soft.tendsto_bare (h : Soft a) (t : ℝ) (J : CutTilt (Sb (Dye X))) :
    Tendsto (fun i => pay a t i (J.refMap fun K => bare X K i)) U.f (𝓝 (cash a t J)) := by
  have e : (fun x => wrap X (bare X x)) = id := funext (wrap_bare X)
  simpa only [e, CutTilt.refMap_id] using
    h.tendsto_pay J (bare X) (tendsto_const_nhds (x := t))

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
