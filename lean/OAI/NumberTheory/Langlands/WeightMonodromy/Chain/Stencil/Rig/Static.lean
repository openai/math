module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Rig.Yield
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Rig.Chamber
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Rig.Enhance
public import OAI.NumberTheory.Langlands.Bose.FreshWindowAPI.FreshWindow

/-!
# Static accounting and raw seam estimate

Test lower bound: by the poly route, redemption and zero face,
we obtain static enhanced price plus an occupation gain. Static gain
recovers both preheat and difference-enhancement costs. Occupation
covers **two** slit restorations with enough left over for the
claim; indeed one restoration is used in the route itself, one in
the transfer inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set Filter Topology Bose Tensor

set_option autoImplicit false

namespace Stencil.Rig

variable {J : Job} {P : Stencil J} (g : Rig P)

open Triple

variable {K F : Type} [Field K] [Fintype F]
  {b : ℝ} {v : F → K} {p : Price Space K} {τ : Tariff K}
  {s : Spot}

lemma ports_bill (hp : p.SheetLaw τ) (u) :
    bill p totalBack (g.ports b v u Prod.fst Prod.snd) =
      bill p totalBack (g.stop b v J.left u id) + bill p totalBack (g.stop b v J.right u id) := by
  rw [← total_pair hp,g.pull_stop,g.pull_stop]
  rfl

def bumpCost (b s u) :=
  ∫ z, g.load s u z - g.foundation s z ∂(beta b)

variable [BetaAPI]

private lemma integrable_diff (hb : 0 < b) {f k : Space → ℝ}
    (hf : IsPL f) (hk : IsPL k) (e : k =ᶠ[𝓝 0] f) :
    Integrable (fun z => f z - k z) (beta b) := by
  apply BetaAPI.integrable_pl hb (hf.sub hk)
  filter_upwards [e] with z hz
  rw [hz,sub_self]
  rfl


lemma bumpCost_sum (hb : 0 < b) (hs : J.Fit s) :
    g.bumpCost b s 0 + g.freight b s + g.balance b s = g.bumpCost b s J.T := by
  have t := J.T_le.trans J.b_le
  have pl : IsPL (g.foundation s) := g.pl_joint (g.body s).isPL
  rw [bumpCost,freight,balance,bumpCost,← integral_add
    (integrable_diff hb (g.pl_load hs J.Hpos.le) pl (g.load_near hs J.Hpos.le))
    (integrable_diff hb (g.pl_hot hs) (g.pl_load hs J.Hpos.le)
      ((g.load_near hs J.Hpos.le).symm.trans (g.hot_near hs)))]
  simp only [sub_add_sub_cancel']
  rw [← integral_add (integrable_diff hb (g.pl_hot hs) pl (g.hot_near hs))
    (integrable_diff hb (g.pl_load hs t) (g.pl_hot hs)
      ((g.hot_near hs).symm.trans (g.load_near hs t)))]
  simp only [sub_add_sub_cancel']

lemma double_restore (hb : 0 < b) : g.restore b + g.restore b ≤ g.shortfall := by
  obtain ⟨hi,hs⟩ := g.deficit_beta hb
  have h : g.restore b ≤ (∫ z, g.deficit z ∂(beta b)) / 2 := by
    rw [restore,← integral_div]
    exact integral_mono_of_nonneg
      (ae_of_all _ (fun z => sub_nonneg.mpr (g.slit_le z)))
      (hi.div_const _) (ae_of_all _ g.deficit_half)
  linarith

variable [FreshWindowAPI] [Nonempty F]
  (hp : p.MetricLaw τ) (hsd : τ.side = 0) (hb : 0 < b) {q : ℕ}
  (hv : Fresh p τ q (fun _ : Unit => v))
  (hw : 4*J.Q ≤ q*J.bottom)

include hp hsd hb hv hw

omit [BetaAPI] in
lemma stop_fee (hs : J.Fit s) {u} (hu : u ≤ J.H) :
    bill p totalBack (g.stop b v s u id) =
      ↑(meanWidth ((g.body s).bridge (g.body s) g.σ) * Real.log (Nat.card F) +
        g.bumpCost b s u) := by
  have band {a} (ha : a ≤ J.H) :
      InBand J.bottom (q*J.bottom) (g.body s) (g.sea s a) :=
    { g.sea_in hs ha with
      mem := fun z hz =>
        let h := (g.sea_in hs ha).mem z hz
        ⟨h.1,h.2.trans_le hw⟩ }
  have e := FreshWindowAPI.join hp hsd hb hv (f := fun _ => g.sea s u)
    (g := fun _ => g.sea s u) (fun _ => ⟨_,band hu, band hu⟩) g.σ
  rw [total_bill, stop, both,g.twin_burst,burst_eq,burst_eq]
  simp only [Function.comp_id,bumpCost,load,foundation,g.joint_eq]
  rw [show (pt 0 0 + ·) = id from funext fun _ => zero_add _, Sheet.place_id]
  simpa only [Fintype.prod_unique,Fintype.sum_unique] using! e

lemma stop_gain (hs : J.Fit s) :
    bill p totalBack (g.stop b v s J.T id) =
      bill p totalBack (g.stop b v s 0 id) + g.freight b s + g.balance b s := by
  rw [g.stop_fee hp hsd hb hv hw hs (J.T_le.trans J.b_le),
    g.stop_fee hp hsd hb hv hw hs J.Hpos.le,
    ← g.bumpCost_sum hb hs, ← add_assoc,← add_assoc,EReal.coe_add,EReal.coe_add]

variable [SheetAPI]

lemma static_gain :
    bill p totalBack (g.ports b v J.T Prod.fst Prod.snd) =
      bill p totalBack (g.ports b v 0 Prod.fst Prod.snd) + g.totalFreight b + g.totalBalance b := by
  rw [g.ports_bill hp.toLaw.sheet,g.ports_bill hp.toLaw.sheet,
    g.stop_gain hp hsd hb hv hw J.leaf_left.toFit,
    g.stop_gain hp hsd hb hv hw J.leaf_right.toFit,
    totalFreight,totalBalance,EReal.coe_add,EReal.coe_add]
  ac_rfl

variable [ReadAPI] [ChordAPI] [ScalarAPI] [Penalty.Amplify.API]

lemma trial_estimate (hvi : ∀ t, τ.charge (v t) ≤ 0) {C} (hC : 0 ≤ C)
    (loss : Penalty.Loss τ (C/b)) (rich : g.Rich C b)
    (n : Lens Space) (hn : n.Upgrade g.common g.slit) :
    bill p totalBack (g.ports b v 0 Prod.fst Prod.snd) + g.totalFreight b +
      g.restore b + g.claim ≤ bill p totalBack (g.trial b v n) := by
  refine g.exchange hp hsd hb hC loss rich totalBack _
    (g.targetShape b v (Arena.embed K) Arena.L Arena.R) _
    (g.totalBalance b - g.restore b) ?_ ?_
  · rw [g.map_target b v _ _ (Arena.proj_embed _) (Arena.proj_L _) (Arena.proj_R _),
      add_assoc, ← EReal.coe_add, add_sub_cancel, ← g.static_gain hp hsd hb hv hw]
    exact le_rfl
  · refine (g.route (Arena.embed K) (ReadAPI.law hp hsd hb _) hvi Arena.L Arena.R hn).trans
      (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_))
    linarith only [g.double_restore hb]

lemma gap_charge {k} (a : g.Accurate v k τ b) {C} (hC : 0 ≤ C)
    (loss : Penalty.Loss τ (C/b)) (rich : g.Rich C b) :
    g.charge b v p last last + g.claim ≤
      meanFee (g.charge b v p last k) (g.charge b v p k last) :=
  g.from_test hp hsd hb a (g.trial_estimate hp hsd hb hv hw a.integral hC loss rich)

end Stencil.Rig
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
