module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Leaf
public import OAI.NumberTheory.ShaAV.SF.Assembly.Discrepancy

/- Modified from ShaFiniteness.Assembly.Harvest; see also credits in ShaFiniteness. -/

/-!
# Threshold selection on a leaf
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Activation Terminal

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {u : ParamV} {a : ActDataV u} {n k : ℕ}

namespace LeafV
variable (x : LeafV a n k)

def gap (i : Step n k) (b : Bool) (M N : x.scene.Cut) : ℝ :=
  ∑ w ∈ (x.event i b).ev,
    dist (x.scene.dose.bar x.scene.slot w u.P
      ((x.scene.P.vert (Op.gate ((x.event i b).gate w))).map M))
      (x.scene.dose.bar x.scene.slot w u.P N)

def toll (i : Step n k) (b : Bool) (M N : x.scene.Cut) : ℝ :=
  proxyV u x.s a.script.g (x.event i b).ev.card
    (x.scene.dose.cost x.scene.slot M)
    (x.scene.dose.cost x.scene.slot N)
    (x.gap i b M N)

def credit (M : x.scene.Cut) := pair (indic M) (x.scene.showFlag x.signal)

open MeasureTheory

omit [TapeTheory] [FlagTheory] [PriceTheory] in
private lemma window_size : volume.real window ≤ 1e21 := by
  norm_num [window,Real.volume_real_Ioc,ParamV.C0]

variable {J K : x.scene.Flag}

lemma credit_integral (hj : x.scene.Test J) :
    (∫ t in window, x.credit (cut J t)) = pair J (x.scene.showFlag x.signal) := by
  rw [← spread_pair,
    hj.simple.spread_eq (by simp) hj.cap, ind_top, pair_anchor_left,
    (x.S.embed_realize x.scene.slot).len_push, x.len_signal]
  simp only [mul_zero, zero_add]
  rfl

lemma cost_small (hj : x.scene.Test J) :
    SmallIntegral window (fun t => x.scene.dose.cost x.scene.slot (cut J t)) (u.X ^ 52 * x.s) :=
  ⟨hj.simple.integrableOn _, hj.cost.trans
    (by change scale x.scene.q * _ ≤ _ * scale x.scene.q; money)⟩

lemma toll_small (hj : x.scene.Test J) (hk : x.scene.Test K)
    {i} (b) (h : x.scene.Tracks J (x.switch i) K) :
    SmallIntegral window (fun t => x.toll i b (cut J t) (cut K t)) (x.s / (u.Y : ℝ) ^ 15) := by
  refine proxy_smallV window_size x.pos a.script.g_pos (x.event i b).card_pos
    (x.event i b).mass (x.cost_small hj) (x.cost_small hk) ?_
  simp_rw [gap, dist_comm _ (x.scene.dose.bar _ _ _ (cut K _))]
  have t := discrepancyV (x.event i b).ne x.pos window ?_ (h _ _ (x.realizes i b))
  · convert t using 1
    funext w
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [x.scene.cut_screen, x.scene.cut_screen, SceneV.targetFlag, BAction.cut_route]
    rfl
  · intro w
    rw [rate_F, (x.scene.grade w).total_eq]
    have e : total x.scene.Cut = _ := x.scene.vol
    change u.P * total x.scene.Cut ≤ _
    rw [e, actSlot_width]
    change u.P * (x.s * _) ≤ _
    money [x.pos]

/-- One threshold (hence one base mask) pays all tests. -/
lemma harvest (h : x.scene.Active) :
    ∃ (M : x.scene.Cut) (N : Step n k → x.scene.Cut),
      x.scene.S.Mask x.scene.slot M ∧ (∀ i, x.scene.S.Mask x.scene.slot (N i)) ∧
      AheadV (targetV u) x.s (x.credit M) (fun i b => x.toll i b M (N i)) := by
  obtain ⟨J,hj,sig,tr⟩ := h
  choose K hk track using (fun i => tr (x.switch i))
  obtain ⟨t,-,good⟩ := aheadV measurableSet_Ioc window_size x.dim x.pos
    (hj.simple.integrableOn x.credit)
    (by
      have nn : 0 ≤ shrinkV u := by money
      rw [x.credit_integral hj, x.show_signal, pair_dil_right nn]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left sig nn)
      change x.s / _ ≤ shrinkV u * (x.s / _)
      rw [shrinkV, div_mul_div_comm, one_mul, ← pow_add])
    (fun i b => x.toll_small hj (hk i) b (track i))
  exact ⟨_, _, hj.mask t, fun i => (hk i).mask t, good⟩

end LeafV
end Assembly
end OAI.NumberTheory.ShaFiniteness
