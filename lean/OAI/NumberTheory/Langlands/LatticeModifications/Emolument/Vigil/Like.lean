module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Price

/-! # Authorization: through ordinary marks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

namespace Vigil

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable {v : Vigil x U y} {i : I} {h : ℝ} {r : v.Fee} {A : Badges}

lemma Backed.screen_annual {j b} (bk : v.Backed i j h) (seen : v.Seen j b)
    (r : v.Fee) :
    Sync (v.a.lamps j).Cut ((v.annual.plate 0 r).cut j b)
      ((v.a.h j).showCut (v.tag i b.pay r j)) := by
  unfold tag
  rw [← bk.same]
  exact Sync.map id (fun _ => (v.a.h j).showCut)
    (reseat_sync (g := v.gear j) seen.wire.symm _)

lemma Tiny.budget {M N : v.Notes A} (f : v.Tiny i A M N)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ j in (v.year i).f, gap (M j) (N j) / (v.reg i A).money.unit j < ε :=
  Tendsto.eventually f (gt_mem_nhds ep)

lemma Backed.error {j b} (bk : v.Backed i j h)
    {m : I → Marker} (num : v.Numbered j A (m j))
    {M N : v.Notes A} {P Q : PIT.Plate v.a.lamps}
    (f : Sync (v.a.lamps j).Cut (P.cut j b) ((v.a.h j).showCut (M j)))
    (g : Sync (v.a.lamps j).Cut (Q.cut j b) ((v.a.h j).showCut (N j)))
    {ε : ℝ} (bd : gap (M j) (N j) / (v.reg i A).money.unit j < ε * v.W) :
    dist ((v.a.lamps j).ν ((P.cut j b).defect (Q.cut j b)) / v.s₀.unit m j) 0 < ε := by
  have wp := bk.width ▸ (v.a.h j).pos
  have up : 0 < (v.reg i A).money.unit j := (v.reg i A).crate.cash_pos j
  have rate : v.s₀.unit m j = (v.reg i A).money.unit j :=
    num.trans (one_mul _).symm
  have nn (X) : 0 ≤ (v.a.lamps j).ν X :=
    mul_nonneg (v.a.lamps j).pos.le ((len _).nonneg _)
  rw [rate, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (nn _) up.le),
    (bk.synced f g).1, ← sub_div, div_right_comm, div_lt_iff₀ wp]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_self _ (gap_nonneg ..)) up.le) bd

namespace Painted

open CategoryTheory.Langlands

variable [LocalCore C] [SemTensor C] [TailTensor C]
variable [PrintingKit] (paint : v.Painted)
include paint

lemma like (b : v.Bounded h r) {d : v.Copy} (ready : v.Ready h r d) :
    v.Like (v.annual.plate 0 r) (v.raw d) := by
  intro z
  unfold PIT.OrdLE PIT.Ble PIT.Small
  simp only [Metric.tendsto_nhds, ← forall_and]
  intro a m ord ε ep
  rw [← eventually_and]
  apply v.a.epoch.eventually_iff.mpr
  filter_upwards [ready, paint.safe h, paint.page ord,
    v.a.epoch.eventually_iff.mp (paint.seen ord)] with i ready safe page seen
  have safe := safe _ page.1
  obtain ⟨f,g⟩ := safe.high b (ready _ safe.ok)
  have ep := mul_pos ep paint.pos
  filter_upwards [seen, page.2.paid, safe.backed, f.budget ep, g.budget ep]
    with j see e bk f g
  rw [← e] at f g
  have n := see.2
  have s := bk.screen_annual see.1 r
  have t := bk.screen see.1 d
  exact ⟨bk.error n s t f, bk.error n t s g⟩

theorem authorization : v.Authorized where
  pos := paint.pos
  seen _ _ _ := paint.seen
  exists_ready := paint.exists_ready
  rolls {h _ _} _ ready := by
    filter_upwards [ready, paint.backed h] with i page z
    refine ⟨page, z.mono ?_⟩
    intro j bk
    have del A ok := bk.delivered ok (page A ok)
    exact ⟨bk, del, fun _ seen => bk.paid seen (del _ (bk.bands seen.enrolled))⟩
  hi b ready := paint.like b ready
  lo b ready := paint.like (b.add paint.pos.le) (paint.raise b paint.pos.le ready)
  settles {h _} b :=
    (paint.safe h).mono fun _ safe A ok => ((safe A ok).settles_and_page b).1

end Painted

end Vigil
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
