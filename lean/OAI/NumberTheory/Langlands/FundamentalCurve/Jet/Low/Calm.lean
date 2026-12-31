module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Desk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Balance.EdgeBalance
import OAI.NumberTheory.Langlands.Sb.SbPair

/-!
# Rank cap from upper sandwich
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {i : Box L} {f a b : Profile G} {v : ℝ} {C : R.Bundle}

local notation:max "S" => l.slots.slot v f
local notation:max "T" => C.tensor (l.slots.slot v f)
local notation:max "F" => flag l i f v
local notation:max "D" => AF.sub (tLeft C.gen)
local notation:max "gr" => grade l i f v C
local notation:max "cy" => cyl l i f v C
local notation:max "dom" => Steps l f

namespace Test

open CategoryTheory.Langlands

variable {h : ℝ} {X : (C.tensor (l.slots.slot v f)).Cut} {Y Z : TimeGroup G → C.Cut}
variable (s : Test l i f v C X Y Z h)
include s

local notation:max "δ" => Balance.deviation (Ranked.subrank _) (Ranked.subrank _) (AF.sub (tLeft C.gen)) h X

variable [Ambient R]

omit [Ambient R] in
private theorem near {z} (hz : z ∈ tsupport f)
    (u) (lo : F b ≤ u) (hi : u ≤ F a) :
    δ u - δ (F b) ≤ gap (gr X a b) (cy (Z z) a b) := by
  have k := (tLeft C.gen).sub_mono lo
  refine le_trans ?_ ((le_add_of_nonneg_right (gap_nonneg ..)).trans
    (gap_grCut_add k ((tLeft C.gen).sub_mono hi) X ((tRight _).sub (Z z))))
  refine le_trans ?_ (sub_le_sub_left (rk_mono inf_le_right) _)
  conv_rhs => rw [← sub_sub_sub_cancel_right _ _ (rk (D (F b))), rk_grCut_sub k,
    rk_grCut_sub k, Sb.rk_cyl_inf, Sb.rk_cyl_inf]
  simp only [Balance.deviation, Ranked.subrank_apply]
  linarith only [mul_nonneg (sub_nonneg.mpr (s.rank_bound z hz)) (sub_nonneg.mpr (rk_mono lo))]

private theorem approx (ha : dom a) (hb : dom b) (ab : a ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ u, F b ≤ u → u ≤ F a → δ u - δ (F b) ≤ (rk (F a) - rk (F b)) * ε := by
  refine s.splits.induction_edge_on ha hb ab (fun a b =>
    ∀ u, F b ≤ u → u ≤ F a → δ u - δ (F b) ≤ (rk (F a) - rk (F b)) * ε) ?_ ?_ ?_
  · intro u lo hi
    rw [le_antisymm hi lo, sub_self, sub_self, zero_mul]

  · intro a b c _ _ _ ab bc k l u lo hi
    linarith only [Balance.supermod (Ranked.subrank _) (Ranked.subrank _) D h X
      (tLeft C.gen).sub_mono (tLeft_exact _).sub_inf u (F b),
      k _ le_sup_right (sup_le hi (s.anti ab)), l _ (le_inf lo (s.anti bc)) inf_le_right]
  · intro z hz
    have hz' : z ∈ tsupport f := by
      refine closure_mono ?_ hz
      intro y hy h
      have e : b y ≤ 0 := (hb.2 y).trans_eq h
      exact hy (by rw [Profile.sub_apply, max_eq_right (sub_nonpos.mpr (e.trans (a.nonneg y)))])
    filter_upwards [Profile.edge_valid dom z, s.small z hz' ε hε] with j hj hj' u lo hi
    rw [s.span hj.1 hj.2.1 hj.2.2]
    exact (s.near hz' u lo hi).trans ((le_add_of_nonneg_left (gap_nonneg ..)).trans hj')

private theorem rise (ha : dom a) (hb : dom b) (ab : a ≤ b)
    (u) (lo : F b ≤ u) (hi : u ≤ F a) :
    rk (X ⊓ D u) - rk (X ⊓ D (F b)) ≤ h * (rk u - rk (F b)) := by
  have e : δ u - δ (F b) ≤ (rk (F a) - rk (F b)) * 0 :=
    ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id.const_mul _)) (eventually_mem_nhdsWithin.mono
        fun ε hε => s.approx ha hb ab ε hε u lo hi)
  simp only [Balance.deviation, Ranked.subrank_apply] at e
  linarith only [e]

theorem cap (ha : dom a) (hb : dom b) (ab : a ≤ b) :
    Cap C S (F b) (F a) (gr X a b) h := by
  refine ⟨Desk.rat hb, Desk.rat ha, s.anti ab, le_grCut, grCut_le ((tLeft _).sub_mono (s.anti ab)),
    s.nonneg, fun u lo hi => ?_⟩
  rw [grade, grCut_inf ((tLeft _).sub_mono lo) ((tLeft _).sub_mono hi),
    rk_grCut_sub ((tLeft _).sub_mono lo)]
  exact s.rise ha hb ab u lo hi

theorem rank_le : rk X ≤ h * (S).rank := by
  have e := s.rise s.dom0 s.domf bot_le ⊤ le_top (by rw [s.start_flag])
  rwa [s.end_flag, AF.sub_top, AF.sub_bot, inf_top_eq, inf_bot_eq, Sb.rk_bot, Sb.rk_bot,
    Sb.rk_top, sub_zero, sub_zero] at e


private theorem portion (ha : dom a) (e : rk X = h * (S).rank) :
    rk (X ⊓ D (F a)) = h * rk (F a) := by
  apply le_antisymm
  · have k := s.rise ha s.domf ha.2 (F a) (s.anti ha.2) le_rfl
    rwa [s.end_flag, AF.sub_bot, inf_bot_eq, Sb.rk_bot, Sb.rk_bot, sub_zero, sub_zero] at k
  · have k := s.rise s.dom0 ha bot_le ⊤ le_top (by rw [s.start_flag])
    rw [AF.sub_top, inf_top_eq, e, Sb.rk_top] at k
    change _ ≤ h * ((S).rank - _) at k
    linarith only [k]

theorem tight (ha : dom a) (hb : dom b) (ab : a ≤ b) (e : rk X = h * (S).rank) :
    rk (gr X a b) - rk (D (F b)) = h * (rk (F a) - rk (F b)) := by
  rw [grade, rk_grCut_sub ((tLeft _).sub_mono (s.anti ab)),
    s.portion ha e, s.portion hb e, mul_sub]

end Test

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
