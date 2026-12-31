module

public import OAI.Optimization.Langlands.Thermal.Heat
public import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Score.PairLayer
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Invariance of the lower envelope under lattice embedding

Wins persist on extension by a probe or other rank-preserving embedding.
Given a cut in the larger lattice, project to an [0, 1]-flag by taking
HN for its intersection degree on the small lattice. Averaged over
levels, this can only reduce price.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {L M : Type*}
variable [CompleteLattice L] [Ranked L] [CutOK L]
variable [CompleteLattice M] [Ranked M] [CutOK M]

theorem projected_layer (e : RankHom L M) (he : e.scale = 1) (x : M) :
    ∃ A : Score L, A.InRange 0 1 ∧ ∀ F : Score L, F.Bounded →
      (e.mapScore F).pair (Score.ind x) ≤ F.pair A := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  let D : Degree L := {
    toFun := fun y => ↑(rk (x ⊓ e y))
    bot := by simp
    top_ne_bot := EReal.coe_ne_bot _
    bounded := ⟨rk x, fun _ => EReal.coe_le_coe (rk_mono inf_le_left)⟩
    supermod := fun y z => by
      simp only [map_sup, map_inf, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simpa only [Score.ind_pair_ind] using
        Score.supermodular_pair_ind (Score.bounded_ind x).l2.l1 (e y) (e z)
    usc := (continuous_coe_real_ereal.comp
      (continuous_rk.comp (lipschitz_rk_inf.continuous.comp
        (continuous_const.prodMk e.continuous)))).upperSemicontinuous }
  have net (t y) : D.net t y = ↑(rk (x ⊓ e y) - t * rk y) := by
    rw [Degree.net, EReal.coe_sub]
  have bot : D.IsOpt 1 ⊥ := by
    unfold Degree.IsOpt
    rw [← D.net_hn_ge]
    apply le_antisymm
    · rw [D.net_hn_ge]
      exact D.net_le_profit ..
    rw [net, net, EReal.coe_le_coe_iff]
    simp only [one_mul, map_bot, inf_bot_eq, rk_bot, sub_self, sub_nonpos]
    exact (rk_mono inf_le_right).trans_eq (by rw [e.rk_apply, he, one_mul])
  have top : D.IsOpt 0 ⊤ := by
    refine (D.net_le_profit ..).antisymm ?_
    rw [← D.net_hn_ge, net, net, EReal.coe_le_coe_iff]
    simpa using rk_mono (inf_le_left (a := x) (b := e (D.hn.ge 0)))
  have r : D.hn.InRange 0 1 :=
    ⟨(Score.ge_eq_top ..).mp (top_unique top.le_hn_ge),
      (Score.gt_eq_bot ..).mp (bot_unique bot.hn_gt_le)⟩
  have mean : D.hn.mean = rk x := by
    rw [D.mean_hn, Degree.total]
    change (↑(rk (x ⊓ e ⊤)) : EReal).toReal = rk x
    simp
  refine ⟨_, r, fun F h => ?_⟩
  obtain ⟨i, h₁⟩ := Score.pair_ind_by_layer ((h.mapScore e).l2.l1) x
  obtain ⟨j, h₂⟩ := r.bounded.pair_by_layer h.l2.l1
  rw [h₁, F.pair_comm, h₂]
  refine integral_mono i j fun t => ?_
  rw [Score.pairLayer, mean]
  exact sub_le_sub_right (EReal.coe_le_coe_iff.mp (D.le_pair_hn _)) _

namespace Legs

variable {C : Climate} {F : Legs C L} {G : Legs C M}
variable (e : RankHom L M) (he : e.scale = 1) (h : ∀ l, G.X l = e.mapScore (F.X l))

private theorem levels (F : Legs C L) {A : Score L} (r : A.InRange 0 1) (l) :
    IntegrableOn (fun t => F.μ l (A.ge t)) (Set.Ioc 0 1) ∧
    (∫ t in Set.Ioc 0 1, F.μ l (A.ge t)) = C.a l * (dye (C.a l) (F.X l)).pair A := by
  let Y := dye (C.a l) (F.X l)
  obtain ⟨i, h⟩ := (dye_bounded (F.bounded l) (C.a l)).pair_by_layer r.l2.l1
  have f : (Set.Ioc 0 1).indicator (fun t => F.μ l (A.ge t)) =
      fun t => C.a l * Y.pairLayer A t := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · simp [Score.pairLayer, ht, ht.not_gt, r.ge_eq_top ht]
    rcases le_or_gt t 1 with ht' | ht'
    · simp [ht, ht', ht.not_ge, Score.pairLayer, μ, mass, Y]
    · simp [ht'.not_ge, ht.not_ge, Score.pairLayer, r.ge_eq_bot ht']
  rw [← integrable_indicator_iff measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    f, integral_const_mul, h]
  exact ⟨i.const_mul _, rfl⟩

include he h

theorem transport_μ (l x) : G.μ l (e x) = F.μ l x := by
  unfold μ mass dye
  rw [h, ← e.mapScore_ind, ← e.mapScore_map, e.pair_mapScore, he, one_mul]

theorem transport_out (x) : G.out (e x) = F.out x :=
  av_congr fun i => transport_μ e he h (some i) x

theorem transport_price (z x) : G.price z (e x) = F.price z x := by
  rw [price, transport_μ e he h, ← (show e ⊤ = ⊤ from e.map_top'), transport_out e he h,
    transport_out e he h]
  rfl

theorem low_le_price (z : ℝ) (x : M) : F.low z ≤ G.price z x := by
  let s := Set.Ioc (0:ℝ) 1
  obtain ⟨A, r, p⟩ := projected_layer e he x
  have i (l) : Integrable (fun t => F.μ l (A.ge t)) (volume.restrict s) :=
    (levels F r l).1
  have pair (l) : (dye (C.a l) (G.X l)).pair (Score.ind x) ≤ (dye (C.a l) (F.X l)).pair A := by
    rw [dye, h, ← e.mapScore_map]
    exact p _ (dye_bounded (F.bounded l) (C.a l))
  have root : (∫ t in s, F.μ none (A.ge t)) ≤ G.μ none x := by
    rw [(levels F r none).2]
    exact mul_le_mul_of_nonpos_left (pair none) (neg_nonpos.mpr (inv_nonneg.mpr C.rpos.le))
  have endpoint : G.out x ≤ ∫ t in s, F.out (A.ge t) := by
    simp only [out]
    rw [integral_av (fun _ => i _)]
    refine av_mono fun j => ?_
    rw [(levels F r (some j)).2]
    exact mul_le_mul_of_nonneg_left (pair _) (inv_nonneg.mpr C.θpos.le)
  have ic (u : ℝ) : Integrable (fun _ => u) (volume.restrict s) := integrable_const _
  have eq (u : ℝ) : (∫ _t in s, u) = u := by simp [s]
  have io : Integrable (fun t => F.out (A.ge t)) (volume.restrict s) :=
    integrable_av (fun _ => i _)
  have ir := (i none).const_mul (Real.exp (z / C.r))
  have ie := ((ic (F.out ⊤)).sub io).const_mul (Real.exp (-z / C.θ))
  calc
    F.low z = ∫ _t in s, F.low z := (eq _).symm
    _ ≤ ∫ t in s, F.price z (A.ge t) :=
      integral_mono (ic _) (ir.add ie) (fun t => F.low_le z (A.ge t))
    _ ≤ G.price z x := by
      simp only [price]
      simp only [Pi.sub_apply] at ie
      rw [integral_add ir ie, integral_const_mul, integral_const_mul, integral_sub (ic _) io, eq,
        ← transport_out e he h, show e ⊤ = ⊤ from e.map_top']
      gcongr

theorem transport_low (z) : G.low z = F.low z :=
  le_antisymm (le_ciInf fun x => (G.low_le z (e x)).trans_eq (transport_price e he h z x))
    (le_ciInf (low_le_price e he h z))

theorem Wins.transport {z x} (w : F.Wins z x) : G.Wins z (e x) := by
  intro y
  rw [transport_price e he h, w.price_eq]
  exact low_le_price e he h z y

theorem transport_heat : G.heat = F.heat := by
  simp only [heat, transport_low e he h]

end Legs

end OAI.Optimization.Langlands.Thermal

