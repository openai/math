module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Basic

/-!
# Narrowing a soft cut

If a settles by b (a hard trim), every cut sequence under a has
limiting score bounded above by the b limiting degree of its
class; each class has a recovered sequence inside both eventually.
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
omit [Serre.Available] in
lemma compact_lim {α : Type*} [TopologicalSpace α] [CompactSpace α] (U : UFrame I) (f : I → α) :
    ∃ c, Tendsto f U.f (𝓝 c) :=
  ⟨_, (U.ultra.map f).le_nhds_lim⟩

omit [Serre.Available] in
lemma add_real {α : Type*} {l : Filter α}
    {f : α → EReal} {g : α → ℝ} {x : EReal} {y : ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i + (g i : EReal)) l (𝓝 (x + (y : EReal))) :=
  (EReal.continuousAt_add (p := (x, y))
    (.inr (EReal.coe_ne_bot y)) (.inr (EReal.coe_ne_top y))).tendsto.comp
      (hf.prodMk_nhds (EReal.tendsto_coe.mpr hg))

theorem score_near (s : Seeds X)
    (h : Tendsto (fun i => a.c i - b.c i) U.f (𝓝 0)) {d : EReal}
    (hs : Tendsto (fun i => b.score i (s i)) U.f (𝓝 d)) :
    Tendsto (fun i => a.score i (s i)) U.f (𝓝 d) := by
  have w := add_real hs (h.mul (rank_wrap X s))
  rw [zero_mul, EReal.coe_zero, add_zero] at w
  refine w.congr fun i => ?_
  exact ((purse X i).degree.reward_shift _ _ _).symm

omit [Serre.Available] in
private theorem add_zero' {f g : I → EReal} {x : EReal}
    (hf : Tendsto f U.f (𝓝 x)) (hg : Tendsto g U.f (𝓝 0)) :
    Tendsto (fun i => f i + g i) U.f (𝓝 x) := by
  rw [← add_zero x]
  exact (EReal.continuousAt_add (p := (x, 0))
    (.inr (by simp)) (.inr (by simp))).tendsto.comp (hf.prodMk_nhds hg)

variable [NozzleAPI] [U.CI]

theorem Settles.recover (h : Settles a b) (K : Sb (Dye X)) :
    ∃ s : Seeds X, (∀ᶠ i in U.f, s i ≤ a.cut i) ∧ wrap X s = K ∧
      Tendsto (fun i => a.score i (s i)) U.f (𝓝 (b.degree K)) := by
  obtain ⟨s,hs,he,hl⟩ := (NozzleAPI.good b h.hard.valid).2.2 K
  rw [b.degree_apply h.hard.valid.degreeOK]
  exact ⟨s, h.below.mono fun i hi => (hs i).trans hi, he, score_near _ h.diff hl⟩

theorem Settles.score_le (h : Settles a b) (s : Seeds X)
    (hs : ∀ᶠ i in U.f, s i ≤ a.cut i) {d : EReal}
    (hl : Tendsto (fun i => a.score i (s i)) U.f (𝓝 d)) :
    d ≤ b.degree (wrap X s) := by
  let t : Seeds X := fun i => s i ⊓ b.cut i
  have he : wrap X t = wrap X s := ((rawPlan U R).sub_inf _ s b.cut).trans
    (show wrap X s ⊓ wrap X b.cut = _ by rw [h.hard.wrap_top, inf_top_eq])
  obtain ⟨c, hc⟩ : ∃ c, Tendsto (fun i => b.score i (t i)) U.f (𝓝 c) :=
    compact_lim _ _
  refine le_trans (b := c) ?_ ?_
  · have h₁ := add_zero' hl (score_near _ h.diff h.hard.score)
    have hz := EReal.tendsto_coe.mpr h.small
    rw [EReal.coe_zero] at hz
    have h₂ := add_zero' (score_near _ h.diff hc) hz
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [hs, h.below] with i hi hbi
    rw [add_comm _ (tab a 0 i : EReal)]
    exact ((purse X i).degree.reward_supermod (a.c i) (s i) (b.cut i)).trans
      (add_le_add (le_tab a (sup_le hi hbi)) le_rfl)
  · rw [b.degree_apply h.hard.valid.degreeOK, Nozzle.d]
    exact le_iSup_of_le t (le_iSup_of_le (fun _ => inf_le_right)
      (le_iSup_of_le he hc.limsup_eq.ge))

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
