module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger
public import OAI.NumberTheory.Langlands.ObsDefs
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Single-page bounds; comparison between pages
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page

open Filter
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {E : Ledger S}
variable {a b : E.Page} {d e : ℝ} {w u : NNReal} {X Y : C}

namespace Holds
variable (h : a.Holds d) (hw : d ≤ w)
include h hw

theorem jet_mono : Monotone (a.jet w (X := X)) := by
  intro x y hxy
  simpa using h.inc hw (aid X) (x := x) (y := y) (by simpa)

theorem den_le (x : S.pred X) : a.den w X ≤ a.jet w x := by
  rw [← h.bot hw]
  exact h.jet_mono hw bot_le

theorem codim (x : S.pred X) :
    rk (⊤ : S.pred (X ⊗ₒ E.T w)) - rk (a.jet w x) =
    E.mult * d * (S.mass X - rk x) := by
  rw [S.rk_top, S.mass_tensor, h.mass, h.rank hw, den, S.rk_lcyl, h.rk_K hw]
  ring

theorem generated_eq {x : S.pred X} {k} (hx : E.lower x k) (he : d ≤ w + k) :
    a.jet w x = E.sections w x ⊔ a.den w X := h.generated hw hx he

theorem jet_clear {x : S.pred X} (hx : E.H.mem x) :
    a.jet w x = S.ten.cyl (E.T w) x ⊔ a.den w X := by
  rw [h.generated_eq hw (h.zero hx) (by simpa), h.clear w hx]

theorem top : a.jet w (⊤ : S.pred X) = ⊤ := by
  simp [h.jet_clear hw E.H.top]

theorem dist_le (x y : S.pred X) :
    dist (a.jet w x) (a.jet w y) ≤ E.mult * d * dist x y := by
  apply (dist_triangle _ (a.jet w (x ⊓ y)) _).trans
  rw [dist_comm (a.jet w x), dist_eq_rdist, rdist_of_le (h.jet_mono hw inf_le_left),
    dist_eq_rdist, rdist_of_le (h.jet_mono hw inf_le_right)]
  simp only [h.rank hw]
  rw [dist_eq_rdist,rdist,gap,gap,inf_comm y]
  exact le_of_eq (by ring)

theorem continuous : Continuous (a.jet w (X := X)) :=
  (LipschitzWith.of_dist_le_mul
    (K := ⟨_, mul_nonneg h.pos.le h.nonneg⟩) (h.dist_le hw)).continuous

omit hw in
theorem exhaust {x : S.pred X} (hx : E.BoundedBelowApprox x) :
    Tendsto (fun w => dist (a.jet w x) (E.sections w x ⊔ a.den w X)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have g : 0 < E.mult * d + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg h.pos.le h.nonneg) one_pos
  obtain ⟨y,hy,dy,k,hk⟩ := hx _ (div_pos hε g)
  have t : Tendsto (fun w : NNReal => (w:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [t.eventually (eventually_ge_atTop d),
    t.eventually (eventually_ge_atTop (d-k))] with w hw hw'
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
  have hy' : a.jet w y ≤ E.sections w x ⊔ a.den w X := by
    rw [h.generated_eq hw hk (sub_le_iff_le_add.mp hw')]
    exact sup_le_sup (h.mono _ hy) le_rfl
  calc
    _ ≤ dist (a.jet w y) (a.jet w x) := by
      rw [dist_eq_rdist, rdist_of_le (sup_le (h.sections_le hw x) (h.den_le hw x)),
        dist_eq_rdist, rdist_of_le (h.jet_mono hw hy)]
      exact sub_le_sub le_rfl (rk_mono hy')
    _ ≤ _ := h.dist_le hw y x
    _ < ε := by
      rw [lt_div_iff₀ g] at dy
      linarith [dist_nonneg (x := y) (y := x)]

end Holds

section
variable {P : RankPP C ℝ} {σ τ : Obs S.toRankPP P} {p : Nat.Primes}

theorem Travels.pre (t : a.Travels d σ.sp p) (hw : d ≤ w) (hu : w ≤ u) (x : S.pred X) :
    P.pre (X ◁ₐ E.rad p w u) (σ.sp (a.jet u x)) = σ.sp (a.jet w x) := t hw hu x

theorem Renders.eq (r : a.Renders d σ.sp) (hw : d ≤ w) {x : S.pred X} {k}
    (hx : E.lower x k) (hk : d ≤ w + k) :
    σ.sp (a.jet w x) = σ.sp (E.sections w x) ⊔ σ.sp (a.den w X) := r hw hx hk

theorem Travels.den_pre (t : a.Travels d σ.sp p) (h : a.Holds d)
    (hw : d ≤ w) (hu : w ≤ u) (X) :
    P.pre (X ◁ₐ E.rad p w u) (σ.sp (a.den u X)) = σ.sp (a.den w X) := by
  rw [← h.bot hw, ← h.bot (hw.trans hu), t hw hu]

theorem Travels.fills (t : a.Travels d σ.sp p) (h : a.Holds d)
    (hw : d ≤ w) (hu : w ≤ u) (X) :
    P.map (X ◁ₐ E.rad p w u) ⊤ ⊔ σ.sp (a.den u X) = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  have e : rk (⊤ ⊓ P.pre (X ◁ₐ E.rad p w u) (σ.sp (a.den u X))) +
      rk (P.map (X ◁ₐ E.rad p w u) ⊤ ⊔ σ.sp (a.den u X)) =
      rk (⊤ : P.pred (X ⊗ₒ E.T w)) + rk (σ.sp (a.den u X)) :=
    P.len.exchange ..
  have v {z : NNReal} (hz : d ≤ z) :
      rk (⊤ : P.pred (X ⊗ₒ E.T z)) - rk (σ.sp (a.den z X)) =
        σ.scale * (E.mult * d * (S.mass X - rk (⊥ : S.pred X))) := by
    rw [← σ.sp_top, σ.rk_sp, σ.rk_sp, ← h.bot hz, ← mul_sub, h.codim hz]
  rw [top_inf_eq, t.den_pre h hw hu] at e
  linarith only [e, v hw, v (hw.trans hu)]

theorem Travels.map_jet (t : a.Travels d σ.sp p) (h : a.Holds d)
    (hw : d ≤ w) (hu : w ≤ u) (x : S.pred X) :
    P.map (X ◁ₐ E.rad p w u) (σ.sp (a.jet w x)) ⊔ σ.sp (a.den u X) =
    σ.sp (a.jet u x) := by
  rw [← t.pre hw hu, P.map_pre, inf_comm, inf_sup_assoc_of_le _
      (σ.mono (h.den_le (hw.trans hu) x)), t.fills h hw hu, inf_top_eq]

attribute [local instance] RankMetric.topologicalLattice

/-- Cross two pages rendered after (possibly different) specializations.
High-width containment of the specialized denominators means the second
packet is the restriction of the first. -/
theorem cross_den (σ τ : Obs S.toRankPP P)
    (ha : a.Holds d) (hb : b.Holds e)
    (ra : a.Renders d σ.sp) (rb : b.Renders e τ.sp)
    (ta : a.Travels d σ.sp p) (tb : b.Travels e τ.sp p)
    (h : ∀ u (x : S.pred X), σ.sp (E.sections u x) = τ.sp (E.sections u x))
    (k : ∃ᶠ u in atTop, σ.sp (a.den u X) ≤ τ.sp (b.den u X))
    (hd : d ≤ w) (he : e ≤ w) (x : S.pred X) :
    τ.sp (b.jet w x) = σ.sp (a.jet w x) ⊔ τ.sp (b.den w X) := by
  obtain ⟨y,hy,ly⟩ := ha.dense x
  apply tendsto_nhds_unique_of_eventuallyEq
    ((τ.continuous.comp (hb.continuous he)).continuousAt.tendsto.comp hy)
    (((σ.continuous.comp (ha.continuous hd)).continuousAt.tendsto.comp hy).sup_nhds
      tendsto_const_nhds)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨c,hc⟩ := ly n
  have g : Tendsto (fun u : NNReal => (u:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  obtain ⟨u,ku,hu,hdu,heu⟩ := (k.and_eventually ((eventually_ge_atTop w).and
    (g.eventually ((eventually_ge_atTop (d-c)).and (eventually_ge_atTop (e-c)))))).exists
  have r : τ.sp (b.jet u (y n)) = τ.sp (b.den u X) ⊔ σ.sp (a.jet u (y n)) := by
    rw [ra.eq (hd.trans hu) hc (sub_le_iff_le_add.mp hdu),
      rb.eq (he.trans hu) hc (sub_le_iff_le_add.mp heu),
      h, sup_left_comm, sup_eq_left.mpr ku]
  rw [← ta.map_jet ha hd hu, ← sup_assoc, sup_right_comm, sup_eq_left.mpr ku] at r
  change τ.sp (b.jet w (y n)) = σ.sp (a.jet w (y n)) ⊔ _
  rw [← tb.pre he hu, r, P.pre_sup_map, tb.den_pre hb he hu, sup_comm]

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page
