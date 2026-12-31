module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MoonFinder.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore

/-!
# Minting the coupon
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Salaire

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
  {U : UFrame I} {m : f.records I} {F : Face}
variable {c : Seal.Mode} {k : ℚ} {τ : XP.Narrow (f.years I)}

namespace MoonFinder
variable (b : MoonFinder f U F m c τ k)

/-- Calibrate chamber prices on one unit wave. -/
lemma realized (ps : Perspective b.focus) (v : Hold.Staffed (f.years I) U m F)
    {w d} (h : XP.Live F k w d) :
    ∃ a y n, Swell (f.press m) (m.station U F) w a y n 1 ∧
      (len _).sb (b.fiber d w a) = b.tag w d := by
  let O := f.paid U F m c τ k
  obtain ⟨i, rfl, rfl⟩ := ps.wide (a := O.all) (w := w) (c := d) ⟨h, trivial⟩
  refine ⟨_,_,_, b.focus.wave v i h.white, ?_⟩
  have ran : (b.cashier.actor.seat O.root i.p).range =
      b.fiber i.fee i.w (b.focus.rootSlate i).box := by
    have yaw : b.cashier.actor.fee O.root i.p = i.fee := O.fee_plate i.p
    erw [b.occupied _ _ i.live, yaw]
    rfl
  erw [← ran]
  exact ((len _).rk_monic (b.cashier.monic ps.sharp i.live)).trans
    (b.cashier.price ps i).symm

theorem coupon [OpenWater] (ps : Perspective b.focus)
    (v : Hold.Staffed (f.years I) U m F) (hf : F.Nonempty)
    {vol} (cal : Calories (m.station U F) (f.lamp m) vol)
    (sl : Salad (m.station U F) (f.lamp m) vol)
    {p s} (bck : τ.Backed U F k m p s) : b.Coupon vol := by
  have fnd := bck.choose_spec
  have tight := (fnd.aboard.sail.ward _ _ fnd.fluent.heading fnd.fluent.regular.toRates
    fnd.lit.stretch).holds
  refine ⟨fnd.lit.pos, hf, v, cal, ps.sharp, ?_, ?_, ?_⟩
  · intro w d live
    obtain ⟨r,_,q⟩ := fnd.lit.pledge.quotes w
    have qt := q _ live
    -- dark calculation as XP.Nocturne
    have dark : (τ.duo F k m).lo d = ⊥ := by
      rw [fnd.lit.pledge.flat.low]
      funext i A
      change ((((f.years I) i).lamp.τ).app _).push ⊤ = ⊥
      rw [(fnd.age.lamp i).dark, Mor.zero_push]
    rw [Duplex.Quote, dark] at qt
    have fl : Flavor (m.station U F) (b.fiber d) w (r d / vol w) :=
      sl.flavor ((tight w d live w live.white le_rfl).2 false) qt
    obtain ⟨a,y,n,h,lenA⟩ := b.realized ps v live
    erw [fl.length (Swell.swarm h le_rfl), cal.worthy.price h, one_mul,
      mul_div_cancel₀ _ (cal.pos live.white).ne'] at lenA
    rw [← lenA]
    exact fl
  · intro w u d h h' le a a' h₁ h₂ g
    exact sl.sends h₁ h₂ ((tight w d h u h'.white le).2 false h₁ h₂ g)
  · intro w white
    obtain ⟨a,y,n,h,lenA⟩ := b.realized ps v (XP.live_zero fnd.lit.pos white)
    have all : b.fiber 0 w a = ⊤ := by
      change ((τ.duo F k m).hi 0).salad _ w a = ⊤
      rw [fnd.lit.pledge.flat.zero]
      exact sl.top (Swell.swarm h le_rfl)
    erw [← lenA, all, Length.sb_top, cal.worthy.price h, one_mul]

end MoonFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
