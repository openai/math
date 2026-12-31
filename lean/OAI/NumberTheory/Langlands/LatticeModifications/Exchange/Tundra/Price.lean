module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.TundraLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra.Nickel
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.WitnessSlot
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gilt
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Locket
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Eye lengths

Each eye evaluates a rank-one parcel. Thus its total seen length
is the calibrated volume, and its seen defect is the horizontal
fare at any live yaw. Applies equally to bare or paid eyes,
since we can drop the yaw, re-taking the very same parcel as
a bare observation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra

open Pair Illum Oriel
open DG Lab Emission Supply PIT XP
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Borealis

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
  {F : Face} {m : f.records I} {c : Seal.Mode}
  {t : Narrow (f.years I)} {a : ℚ}
  {e : Spool f U} {wide : Qty → Prop} {pose : Qty → ℚ → Prop}

variable [CastLaw] [Service] [OpenWater] [HarborCore] [MonocleAPI] [DayLaw]
  {p : (f.years I).Buttons} {s : ℕ → ℕ}
  (hb : t.Backed U F a m p s)
  {v : Qty → ℝ}
  (cal : Cuisine.Calories (m.station U F) ((f.years I).lamp m) v)

include hb cal

omit [Db.Law] in
private lemma price {q : (f.bare U F m c).Scope} (i : q.Eye)
    (h : Ok U m ((f.bare U F m c).plate i.p).box) :
    len _ (vault U m h) = v i.w ∧
      ∀ {n fare} (_ : Brilliance t U F a m n fare)
        {y} (_ : Live F a i.w y),
        len _ (vault U m h) - len _ (money h (brow t m y)).obj = fare i.w y := by
  have k := hb.choose_spec
  let w := (f.bare U F m c).root
  have eye : BareLive i.p a w 0 := live_zero k.lit.pos i.live
  have z := (xray_bino hb.life.polished.toStocked eye).paid.swarm
  obtain ⟨g,G,mass⟩ := gild k.age.polished.toSetup (w := w) (p := i.p) i.rank
    (ordinary (F := F) (c := c))
  rw [← root_width i]
  constructor
  · have e := (cal.iff z.toShoal z.white G).mp mass
    rw [one_mul] at e
    exact tendsto_nhds_unique (U.ranked_transfers _ (vault U m h)) e
  · intro n fare brill y live
    have slot : WitnessSlot w i.p := witnessSlot hb i.live
    have R := HarborCore.reckon k.aboard.sail.anchor z slot.forms
    have fee := R.rate (P := ⊤) (Q := brow t m y) (fun _ _ => brill.fee live) G mass
    rw [mul_one] at fee
    exact tendsto_nhds_unique (locket slot.ok k.age.lamp R (brow t m y)) fee

lemma bare_price (x : Bare e F m c wide) (i : x.Eye) :
    len _ (x.hall.wire i) = v i.w :=
  (e.shared.scale.len_eq _).symm.trans (price hb cal i (ok x.finder.bound i)).1

lemma paid_price (u : Paid e F m c t a pose)
    {n fare} (j : Brilliance t U F a m n fare)
    (k : u.Eye) :
    len _ (u.hall.wire k) = v k.w - fare k.w k.fee := by
  have live : Live F a k.w k.fee := k.ok.live
  let i : (f.bare U F m c).all.Eye := retake k 0 ⟨live.white, trivial⟩
  have h := ok u.finder.glass.bound k
  obtain ⟨vol,fee⟩ := price hb cal i h
  change _ = v i.w - fare i.w k.fee
  rw [← vol, ← fee j live, sub_sub_cancel]
  suffices len _ (u.hall.wire k) = len _ (money h (brow t m k.fee)).obj from this
  rw [← nickel u.finder u.lens k]
  exact ((e.shared.scale.rk_eq (u.lens.ι k)).trans
    ((len _).rk_monic (u.lens.cell k).mono)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra
