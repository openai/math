module
public import OAI.NumberTheory.RankCircuits.Dynamo.Competitor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

def longest (t : ℝˢ) := v.segment seed spanMax t 0

private theorem fullSize : Size spanMax := ⟨spanMax_lb,le_rfl⟩
private theorem edge0 : 0 ≤ spanMax := by xrtrop +cash

variable {t : ℝˢ}

private theorem first :
    v.longest t 0 = v.knot seed t :=
  (v.segment_ends short_seed fullSize _ edge0).1

private theorem last :
    v.longest t spanMax = v.knot seed (t-spanMax*tick) :=
  (v.segment_ends short_seed fullSize _ edge0).2

private theorem interior_longest {j} (ht : |t| ≤ clockCap/3) (lo : 1 ≤ j) (hi : j < spanMax) :
    ∃ p, v.D.Fired p v.S (.burn (.one v.row (t-j*tick)) spring) (v.longest t j) := by
  obtain ⟨a,c⟩ := v.interior short_seed fullSize t edge0 lo hi
  rw [← c]
  have h := v.session (short_seed.arc fullSize edge0)
    (show |t-(0:ℕˢ)*tick| ≤ clockCap/2 by xrtrop +cash)
  obtain ⟨p,k⟩ := h.charged a
  exact ⟨p,k.fired⟩


private theorem hot_longest (ht : |t| ≤ clockCap/3) (j) (jk : j ≤ spanMax) :
    rn j * ρ tick ≤ (v.spark t).d (v.longest t j) + 3 * ρ block := by
  have k := tick_bound jk
  rw [rn,readout_eq (by xrtrop +cash),
    ← Scale.res_mul (by xrtrop +cash) (by trop)]
  have low {u p c} (b : (j:ℝˢ)*tick ≤ u) (d : u ≤ 4*T)
      (g : v.D.Fired p v.S (.burn (.one v.row (t-u)) c) (v.longest t j)) :
      ρ (j*tick) ≤ (v.spark t).d (v.longest t j) + 3 * ρ block := by
    have r := v.physics.hot v.trail v.fresh (by trop) (by trop) d g
    rw [← spark] at r
    xrtrop
  by_cases z : j = 0
  · subst j; xrtrop +cash
  rcases jk.eq_or_lt with eq | hi
  · subst j
    refine low (p:=.all v.p.retire) (c:=1) (u:=(spanMax:ℝˢ)*tick + 2*block) (by trop) (by trop) ?_
    rw [v.last,v.knot_seed,← sub_add_eq_sub_sub]
    exact v.fired_spark (by trop)
  obtain ⟨_,g⟩ := v.interior_longest ht (by xrtrop +cash) hi
  exact low le_rfl (by trop) g


private theorem benchmark_longest (ht : |t| ≤ clockCap/3) :
    v.Benchmark spanMax t (v.longest t) (v.competitor t) (v.spark t)
      (ρ tick) dr (3 * ρ block) where
  short := le_rfl
  law := v.law short_seed fullSize t edge0
  legal_Y := by legal
  h0_nonneg := by rtrop
  δ_nonneg := by rtrop
  left := by rw [v.first,v.competitor_eq t crumb_zero]; simp
  right := by rw [v.last,v.competitor_eq t crumb_span]
  hot := v.hot_longest ht
  start := by rw [v.first]; exact v.spark_to_seed (by trop)
  speed _ := v.speed ht
  charge _ _ b := v.competitor_force ht b.le

private theorem stretched (ht : |t| ≤ clockCap/3) {j} (jk : j ≤ spanMax) :
    v.defect seed spanMax j (t-j*tick) ≤ ρ (U^907) := by
  have k := (v.benchmark_longest ht).close jk
  have b := v.competitor_close ht jk
  rw [defect,← v.segment_guess short_seed fullSize t edge0 jk,← longest,
    Pt.d_comm]
  refine (Pt.d_triangle _ (v.competitor t j) _).trans ?_
  rtrop

theorem seed_defect {i} (ik : i ≤ spanMax) (ht : |t| ≤ clockCap/4) :
    v.defect seed spanMax i t ≤ ρ (U^907) := by
  have k := tick_bound ik
  simpa only [add_sub_cancel_right] using v.stretched (t:=t+i*tick) (by trop) ik

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
