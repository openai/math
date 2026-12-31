module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.TundraLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra.Shine
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra.Mirror
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Paid inclusions, and reading a coupon -/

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
  {x : Bare e F m c wide} {u : Paid e F m c t a pose} {i : x.Eye} {k : u.Eye}

lemma slip_money (σ : Slip x u i k) :
    (f.see U).sub σ.incl.range =
      money (ok x.finder.bound i) (brow t m k.fee) := by
  rw [(f.see U).sub_range_of_monic σ.mono, σ.incl_eq]
  exact nickel_post u.finder u.lens k x.finder i σ.box σ.full

variable [CastLaw] [Service] [OpenWater] [HarborCore] [MonocleAPI]
  {p : (f.years I).Buttons} {s : ℕ → ℕ}
  (hb : t.Backed U F a m p s)
include hb

lemma slip {t' a' pose'} {u' : Paid e F m c t' a' pose'} {k'}
    (σ : Slip x u i k) (σ' : Slip x u' i k')
    (h : Quoin t t' U F m i.w k.fee k'.fee) :
    σ.incl.range ≤ σ'.incl.range := by
  have scale : (f.see U).Scales 1 := e.shared.scale
  apply scale.faithful_one.sub_le_sub.mp
  rw [slip_money σ, slip_money σ']
  have slot : WitnessSlot x.O.root i.p := witnessSlot hb i.live
  rw [← root_width i] at h
  exact slot.rates.le h

lemma coupon [WhAPI]
    (σ : Slip x u i k) {Z} {g : Mor Z x.O.seed}
    (w : Wh t U F a m c c x.O.root k.fee g) :
    Party.Shows (y := x.hall) (u := i) σ.incl.range (tUnit _) (g ≫ₐ x.setup.chair.inv) := by
  have live : Live F a i.w k.fee := σ.width ▸ k.ok.live
  obtain ⟨a,b,m,h⟩ := shine x.finder hb w i live
  exact ⟨⟨a,b⟩, mirror x.setup m (h.trans (slip_money σ).symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra
