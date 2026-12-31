module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Capsule.Reserve
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.EpochLaw.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Polar
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Reads.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Fee
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Walk

/-!
# Meeting the local market
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter Pair
open ArithmeticIntersections Arith Supply Solo Pair.Illum Exchange Exchange.Glacier

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}] [Serre.Available.{0}] [DG.Db.Law] [VelocityKit.{0}]
  {W : Palace S} {D : Daylight S} {r : Wall.Reservoir}

variable [W.Installed] [Solo.Desk W] [XP.Service] [Lab.BookLaw] [Abbey W]
  [EpochLaw] [Permafrost.Polar] [SealLaw]

theorem Capsule.localMarket (kiosk : Capsule W r D) : LocalMarket W r D where
  backed _ := kiosk.backed
  loft := kiosk.loft _ true _
  laud h clear := kiosk.laud h clear
  laudY h clear := kiosk.laud h clear
  attractive := by intro _ _ _ _ _ _ x _ _ h clear; exact kiosk.attractive h clear x
  attractiveY := by intro _ _ _ _ _ _ x _ _ h clear; exact kiosk.attractive h clear x
  trades serves up clear both :=
    have h := kiosk.issued _ _ _ _ serves clear both up
    { spool := h.spool
      x := h.x
      y := h.y
      plays y x := by rw [Station.deal_pair]; exact h.plays x y
      exchange y x _ _ _ hv maker lit fee fee' _ _ reads yes := by
        rw [Station.deal_pair]
        exact EpochLaw.exchange (x := x) (y := y) h hv maker
          (kiosk.attractive serves.toSite clear x maker) lit fee fee' (reads.forecast yes)
      canX := EpochLaw.canX h
      canY := EpochLaw.canY h }
  uniform := by
    intro I U H p c C serves up clear both e y ψ rp ip re im
    have h := kiosk.issued _ _ _ _ serves clear both up
    obtain ⟨_, qa⟩ := h.someY
    have direct := bare_direct (h.backedY qa) up y
    obtain ⟨A, _, br⟩ := Permafrost.Polar.bounded (H := H.sky c C D r p) y ψ Complex.reCLM h rp
      (thrift_sponsor (T := H.table c C) y _ re) direct
    obtain ⟨B, _, bi⟩ := Permafrost.Polar.bounded (H := H.sky c C D r p) y ψ Complex.imCLM h ip
      (thrift_sponsor (T := H.table c C) y _ im) direct
    refine ⟨h.pos, A + B, ?_⟩
    filter_upwards [br, bi, eventually_gt_atTop 0] with s re' im' hs q cq u hq
    have test : (H.sky c C D r p).y (H.toPulse c C q) := ⟨q, cq, rfl⟩
    have pos : 0 < (s : ℝ) := by exact_mod_cast hs
    rw [norm_div, norm_pow, Complex.norm_ratCast, abs_of_pos pos,
      div_le_iff₀ (pow_pos pos _), add_mul]
    exact (Complex.norm_le_abs_re_add_abs_im u).trans
      (add_le_add (re' _ test u hq) (im' _ test u hq))

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
