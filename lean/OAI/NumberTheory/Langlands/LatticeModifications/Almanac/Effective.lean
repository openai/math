module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Deployment
public import OAI.NumberTheory.Langlands.Mask.Rich
import OAI.Combinatorics.Langlands.GapSup

/-!
# After refinement

If gifts saturate the budget locally then the width version is
the result of reducing the FG kernel and shedding the excess by
refinement. Here we express it as an asymptotic formula.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Combinatorics.Langlands

open Anchor Filter _root_.Topology

namespace Tariff

lemma tracks_of_tendsto_iff
    {I D : Type*} {U : UFrame I} {X : I → Type*}
    [∀ i, Lattice (X i)] [∀ i, OrderBot (X i)] [∀ i, Ranked (X i)]
    {T : Tariff U X} {k : T.Space} {L : Filter D} [L.NeBot]
    {y : D → ∀ i, X i} {g : D → T.Space} (h : ∀ d, T.Tracks (y d) (g d))
    (t : Tendsto g L (𝓝 k)) {x} :
    T.Tracks x k ↔
      ∀ ε > 0, ∀ᶠ d in L, ∀ᶠ i in U.f, rdist (y d i) (x i) / T.fee i ≤ ε := by
  constructor
  · intro hx ε e
    filter_upwards [Metric.tendsto_nhds.mp t ε e] with d hd
    exact ((h d).tendsto_dist hx).eventually (ge_mem_nhds hd)
  · intro q
    obtain ⟨d,hd⟩ := (q 1 one_pos).exists
    have p : T.Paid x := by
      apply (h d).1.of_gap (B:=1)
      filter_upwards [hd,T.nonneg] with i hi e
      refine le_trans (div_le_div_of_nonneg_right ?_ e) hi
      exact le_add_of_nonneg_left (gap_nonneg ..)
    refine ⟨p,(tendsto_nhds_unique ?_ t)⟩
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    obtain ⟨a,b,c⟩ := exists_between e
    exact (q a b).mono fun j hj =>
      lt_of_le_of_lt (le_of_tendsto ((h j).tendsto_dist p.tracks) hj) c

end Tariff

section

variable {M X : Type*} [GeneralizedBooleanAlgebra M] [Lattice X] [Ranked X] [OrderBot X]

structure CompletePay (x : M → X) (m : M → ℝ) : Prop extends Mask.Split x m where
  rich (b : M) (ε : ℝ) (e : 0 < ε) : ∀ᶠ p : Finpartition b in atBot, Mask.deficit x m p < ε

lemma CompletePay.converges [MetricSpace X] [RankMetric X]
    {x y : M → X} {m : M → ℝ} (h : CompletePay x m)
    (le : x ≤ y) (cost : ∀ b, rk (y b) ≤ m b) (b : M) :
    Tendsto (fun p : Finpartition b => p.parts.sup y) atBot (𝓝 (x b)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [h.rich b ε e] with p hp
  rw [← h.split b p, dist_eq_rdist]
  have g : p.parts.sup x ≤ p.parts.sup y := Finset.sup_mono_fun fun _ _ => le _
  rw [rdist,gap_eq_zero.mpr g,add_zero]
  refine lt_of_le_of_lt ((gap_sup ..).trans ?_) hp
  refine Finset.sum_le_sum fun a _ => ?_
  rw [gap_eq, sup_eq_left.mpr (le a)]
  exact sub_le_sub_right (cost a) _

end

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

namespace Placard

open CategoryTheory.Langlands

/-- The FG and long-width gifts split and are locally rich. -/
structure Redeemed (P : Placard o b T s) (U : UFrame I) (μ : ℝ) : Prop where
  invests : P.Invests U μ
  fg : CompletePay (P.gift U) (budget μ)
  long (W) : Tendsto W U.f atTop → CompletePay (P.giftW U W) (budget μ)

variable {P : Placard o b T s} {U : UFrame I} [U.CI] {μ : ℝ}

lemma Redeemed.tendsto (h : P.Redeemed U μ)
    {W} (t : Tendsto W U.f atTop) (Ω) :
    Tendsto (fun p : Finpartition Ω => p.parts.sup (reduce W ∘ P.gift U))
      atBot (𝓝 (P.giftW U W Ω)) := by
  have e := t.eventually (eventually_gt_atTop 0)
  refine (h.long W t).converges (h.invests.giftW_le e) ?_ Ω
  exact fun a => (rk_reduce e _).trans_le (h.fg.bound a)

lemma Redeemed.earnsW_iff (h : P.Redeemed U μ)
    {W} (t : Tendsto W U.f atTop)
    {g : Plaque S → ∀ i, o.Cuts S (s i).w} (earned : ∀ Ω, P.Earns U Ω (g Ω))
    {Ω x} :
    P.EarnsW U W Ω x ↔
      ∀ ε > 0, ∀ᶠ p : Finpartition Ω in atBot, ∀ᶠ i in U.f,
        dist (p.parts.sup fun a => genRed (W i) (g a i)) (x i)
          / ((T i).unit B.gears (s i).w * W i) ≤ ε := by
  have e := t.eventually (eventually_gt_atTop 0)
  refine (Tariff.tracks_of_tendsto_iff
    (fun p => Tariff.Tracks.finset_sup fun a _ => reduce_tracks e (earned a))
    (h.tendsto t Ω)).trans ?_
  refine forall_congr' fun _ => forall_congr' fun _ => eventually_congr
    (Eventually.of_forall fun _ => eventually_congr ?_)
  filter_upwards [e] with i ei
  rw [max_eq_left ei.le, dist_eq_rdist]
  rfl

end Placard
end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
