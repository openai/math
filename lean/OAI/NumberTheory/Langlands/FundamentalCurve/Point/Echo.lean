module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Clear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ClearRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Tactic.Linarith

/-!
# Echoes: clear answers to specialization

For a cut to have an echo means it specializes identically to some clear cut
(up to the specialization distance, extending the rational case).
On a neutral bundle such answers are unique.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Point

open ArithmeticIntersections Arith Filter Topology

variable {R : Arith} (x : Point R) (A : R.Bundle) (u v w : A.Cut)

theorem spDist_comm : x.spDist A u v = x.spDist A v u := add_comm ..

theorem spDist_triangle :
    x.spDist A u w ≤ x.spDist A u v + x.spDist A v w := by
  unfold spDist
  linarith only [x.spGap_triangle A u v w, x.spGap_triangle A w v u]

theorem spDist_nonneg : 0 ≤ x.spDist A u v :=
  add_nonneg (x.spGap_nonneg ..) (x.spGap_nonneg ..)

theorem spDist_self : x.spDist A u u = 0 :=
  le_antisymm ((x.spDist_le ..).trans_eq (dist_self _)) (x.spDist_nonneg ..)

theorem spGap_le_spDist : x.spGap A u v ≤ x.spDist A u v :=
  le_add_of_nonneg_right (x.spGap_nonneg ..)

structure Echo : Prop where
  clear : A.Clear v
  zero : x.spDist A u v = 0

variable {A u v w}


theorem spGap_sub (hu : A.Visible u) (hv : A.Visible v) :
    x.spGap A u v - x.spGap A v u = rk u - rk v := by
  refine visible_pair (f := fun u v => x.spGap A u v - x.spGap A v u)
    (g := fun u v => rk u - rk v) hu hv
    ((x.continuous_spGap A continuous_fst continuous_snd).sub
      (x.continuous_spGap A continuous_snd continuous_fst))
    ((continuous_rk.comp continuous_fst).sub (continuous_rk.comp continuous_snd)) ?_
  intro u v hu hv
  rw [x.spGap_formula hu hv, x.spGap_formula hv hu, sup_comm]
  abel

theorem spGap_congr {u' v' : A.Cut} (hu : x.spDist A u u' = 0)
    (hv : x.spDist A v v' = 0) :
    x.spGap A u v = x.spGap A u' v' := by
  rw [spDist, add_eq_zero_iff_of_nonneg (x.spGap_nonneg ..) (x.spGap_nonneg ..)] at hu hv
  linarith only [hu.1,hu.2,hv.1,hv.2,x.spGap_triangle A u u' v, x.spGap_triangle A u' v' v,
    x.spGap_triangle A u' u v', x.spGap_triangle A u v v']

theorem spGap_clear (n : A.Neutral) (hu : A.Clear u) (hv : A.Clear v) :
    x.spGap A u v = gap u v := by
  rw [x.spGap_eq hu.asRat hv.asRat, readGap, ← hu.sat_sup_clear hv n,
    x.probe.rkSub_sat (hu.asRat.sup hv.asRat), x.probe.rkSub_sat hv.asRat,
    one_mul, one_mul, gap_eq]


theorem spDist_clear (n : A.Neutral) (hu : A.Clear u) (hv : A.Clear v) :
    x.spDist A u v = dist u v := by
  rw [spDist, x.spGap_clear n hu hv, x.spGap_clear n hv hu]
  rfl

theorem echo_clear (hu : A.Clear u) : x.Echo A u u := ⟨hu, x.spDist_self ..⟩

theorem echo_iff (hu : A.Rational u) : x.Echo A u v ↔ x.ClearCut A u v := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c, dist_eq_zero.mp (by rw [x.rep.dist_sp hu c.asRat, rep_point, h])⟩
  · rintro ⟨c,h⟩
    exact ⟨c, by simpa [x.rep.dist_sp hu c.asRat] using dist_eq_zero.mpr h⟩

namespace Echo

variable {x} (e : x.Echo A u v) {z : A.Cut}
include e

theorem gap_eq (n : A.Neutral) (d : x.Echo A w z) :
    gap v z = x.spGap A u w :=
  ((x.spGap_congr e.zero d.zero).trans (x.spGap_clear n e.clear d.clear)).symm

theorem dist_eq (n : A.Neutral) (d : x.Echo A w z) :
    dist v z = x.spDist A u w :=
  congrArg₂ (· + ·) (e.gap_eq n d) (d.gap_eq n e)

theorem unique (n : A.Neutral) (d : x.Echo A u w) : v = w :=
  dist_eq_zero.mp ((e.dist_eq n d).trans (x.spDist_self ..))


theorem rank (hu : A.Visible u) : rk v = rk u := by
  have b := e.zero
  rw [spDist, add_eq_zero_iff_of_nonneg (x.spGap_nonneg ..) (x.spGap_nonneg ..)] at b
  linarith only [b.1,b.2,x.spGap_sub hu e.clear.asRat.visible]

end Echo

variable [Coherent R]

theorem tendsto_echo (n : A.Neutral) {f : Filter A.Cut} [f.NeBot]
    (c : ∀ᶠ v in f, A.Clear v) (t : Tendsto (fun v => x.spDist A u v) f (𝓝 0)) :
    ∃ v, x.Echo A u v ∧ f ≤ 𝓝 v := by
  have hf : Cauchy f := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε he =>
      ⟨_, c.and (t.eventually (gt_mem_nhds (half_pos he))), ?_⟩⟩
    rintro v ⟨cv,hv⟩ w ⟨cw,hw⟩
    rw [← x.spDist_clear n cv cw]
    refine (x.spDist_triangle A v u w).trans_lt ?_
    rw [x.spDist_comm A v u]
    exact (add_lt_add hv hw).trans_eq (add_halves ε)
  obtain ⟨v, hv⟩ := cauchy_iff_exists_le_nhds.mp hf
  have q : Continuous (fun v => x.spDist A u v) :=
    (x.continuous_spGap A continuous_const continuous_id).add
      (x.continuous_spGap A continuous_id continuous_const)
  exact ⟨v, ⟨n.isRankSub_clear.isClosed.mem_of_frequently_of_tendsto
      c.frequently (show Tendsto id f (𝓝 v) from tendsto_id'.mpr hv),
    tendsto_nhds_unique ((q.tendsto v).mono_left hv) t⟩, hv⟩


theorem echo_of_approx (n : A.Neutral)
    (a : ∀ ε : ℝ, 0 < ε → ∃ v, A.Clear v ∧ x.spDist A u v < ε) :
    ∃ v, x.Echo A u v := by
  have b : ∀ ε : ℝ, ∃ v, 0 < ε → A.Clear v ∧ x.spDist A u v < ε := by
    intro ε
    by_cases h : 0 < ε
    · exact (a ε h).imp (fun _ t _ => t)
    · exact ⟨u, fun k => (h k).elim⟩
  choose v hv using b
  let f := map v (𝓝[>] (0:ℝ))
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have t : Tendsto (fun p => x.spDist A u p) f (𝓝 0) :=
    tendsto_map'_iff.mpr (squeeze_zero' (Eventually.of_forall fun _ => x.spDist_nonneg ..)
      (pos.mono fun ε he => (hv ε he).2.le) (tendsto_id'.mpr nhdsWithin_le_nhds))
  exact (x.tendsto_echo n (eventually_map.mpr (pos.mono fun _ he => (hv _ he).1)) t).imp
    (fun _ h => h.1)


variable {x} in
theorem ClearAt.echo (h : x.ClearAt A) (n : A.Neutral) (hu : A.Visible u) :
    x.Echo A u (x.clearSp' A u) := by
  let g := 𝓝[{v | A.Rational v}] u
  have : g.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu
  let f := map (x.clearSp A) g
  have ev : ∀ᶠ v in g, x.Echo A v (x.clearSp A v) :=
    (show ∀ᶠ v in g, A.Rational v from self_mem_nhdsWithin).mono
      (fun _ r => (x.echo_iff r).mpr (h.clearSp r))
  have t : Tendsto (fun p => x.spDist A u p) f (𝓝 0) := by
    refine tendsto_map'_iff.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => x.spDist_nonneg ..) (ev.mono fun v e => ?_)
      (tendsto_iff_dist_tendsto_zero.mp (show Tendsto id g (𝓝 u) from
        tendsto_id'.mpr nhdsWithin_le_nhds)))
    exact (x.spDist_triangle A u v _).trans (by
      rw [e.zero, add_zero, x.spDist_comm]
      exact x.spDist_le ..)
  obtain ⟨v,e,t⟩ := x.tendsto_echo n (eventually_map.mpr (ev.mono fun _ e => e.clear)) t
  have : Nonempty A.Cut := ⟨u⟩
  rwa [clearSp', (show Tendsto (x.clearSp A) g (𝓝 v) from t).limUnder_eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Point
