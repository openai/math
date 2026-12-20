module

public import OAI.NumberTheory.ShaAV.SF.Activation.Compile
import OAI.NumberTheory.ShaAV.SF.Activation.Launch
import OAI.NumberTheory.ShaAV.SF.Activation.Exhibit
public import OAI.NumberTheory.ShaAV.SF.Activation.Voucher

/- Modified from ShaFiniteness.Activation.Canonical; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open MeasureTheory

variable (v : VoucherV d c.q)

private abbrev ask (t) := (v.plan.ramp t).probe v.plan.ok

private def shrunk : c.P.toBoard.Bases := c.S.shrink c.slot (ask c v 0)

open Classical in
private lemma harness : HarnessV c.P v.w.gauge (shrunk c v) where
  ok := v.w.gauge.ok
  fin := c.S.shrink_fin ..
  le m := c.S.shrink_le _ _ m
  ram m := c.S.ram_le_shrink _ _ m
  extra _ i hi _ hx :=
    ((c.S.mem_shrink _ (ask c v 0)).mp hx).2 _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)

local notation "receipt" => c.critical.receipt (shrunk c v) (HarnessV.fin (harness c v))
local notation "G" => v.w.gauge.G 0

private lemma ramp_web (t) :
    cut (c.ramp v.w v.N) t =
      c.S.web c.slot (ask c v t).block (ask c v t).thinner := by
  rw [ramp, offset, ← (c.fits_depth v.w v.N).add_eq_cadd, Blocks.cut_add, Blocks.glue]
  refine iSup_congr fun i => ?_
  rw [c.rack_inf v.w v.N (c.fresh_depth v.N v.w _), c.cut_depth]
  rfl

private lemma uses_ticket :
    tally receipt (warp (c.P.act G) (c.ramp v.w v.N)) (-(4*C0)) (2*C0) =
      v.plan.ticket c.S.fee := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [cut_warp (v.w.gauge.ok.bijective _), ramp_web]
  exact (c.S.fee_extra (s := c.slot) (p := ask c v t)
    ((v.plan.valid t).mono c.menu)).symm

variable {c} [PriceTheory] {J : ArchKitV d.arena} {Y Z : c.Flag}

private lemma input (h : c.Primer v.w J v.N Y Z) :
    tally receipt (warp (c.P.act G) (c.load v.w v.N Z)) (-3*C0) (2*C0) ≤
      scale c.q * u.X + v.plan.ticket c.S.fee := by
  have rg := (v.w.gauge.ok.Ggood 0).rat
  have s := (h.masked_load.push_act rg).stock
  have le := (harness c v).le
  calc
    _ ≤ tally receipt (warp (c.P.act G) (c.load v.w v.N Z)) (C0 + -(4*C0)) (C0 + 2*C0) :=
      tally_sub_le s.simple (fun t => c.funded.receipt_nonneg le (s.mem t))
        (by norm_num [C0]) (by norm_num [C0])
    _ ≤ tally c.critical.balance Z (-C0) C0 + _ := by
      rw [h.load_ramp, warp_cadd, c.gauge_fix v.w v.w.gauge.ok h.fresh]
      exact c.funded.tally_receipt le h.masked.stock
        ((c.masked_ramp ..).push_act rg).stock h.cap
        (((c.cap_ramp ..).warp _).2.trans (anchor_mono (by money)))
        (by norm_num [C0]) (by norm_num [C0])
    _ ≤ _ := add_le_add h.cost (uses_ticket c v).le

variable {s : SwitchV d.arena c.M} {T : d.script.Bop}

private lemma launch_bridge (h : c.Primer v.w J v.N Y Z) (spec : SpecsV v.w J c.l s T) :
    BridgeV c.P s v.w.gauge T (c.load v.w v.N Z) := by
  intro m hot
  obtain ⟨X,p,j,o,r⟩ := spec.ram m.1 hot m.2
  have e := fun σ => (p σ).finalEligible
  exact ⟨X, fun σ => (e σ).rat, fun σ => (j σ).1.integral, c.full.eligible_bijective e, o,
    h.path_load (c.operator spec).rat p, r⟩

private lemma output (h : c.Primer v.w J v.N Y Z) (spec : SpecsV v.w J c.l s T) :
    tally c.critical.balance
        (warp (c.P.act G) (cadd (c.printFlag v.N T Z) (c.offset v.w v.N)))
        (-3*C0) (2*C0) ≤
      scale c.q * u.X + v.plan.ticket c.S.fee + scale c.q * u.X ^ 40 := by
  have op := c.operator spec
  rw [← op.unwarp_load v.N]
  have vol : c.P.obj.vol ≤ scale c.q := c.vol.le.trans (by
    rw [actSlot_width]; exact mul_le_of_le_one_right (scale_pos _).le (by norm_num))
  refine (launchV c.P c.full vol (harness c v) (launch_bridge v h spec)
    op.bijective op.rat (op.commute (v.w.gauge.ok.Gpure 0) (fun σ => ⟨_,rfl⟩))
    ?_ ((h.masked_load.push_act (v.w.gauge.ok.Ggood 0).rat).stock)).trans
    (add_le_add (input v h) le_rfl)
  refine (c.full.clears op.rat (by money) spec.clears _).mono ?_
  have hc : c.P.capacity = (actSlot c.q).nu := by
    rw [Plate.capacity, c.vol]
    exact (actSlot c.q).rate_mul
  rw [hc, mul_right_comm]
  exact mul_le_of_le_one_left (by money) (by linarith [(actSlot_nu_bounds c.q).2])

/-- Degree deficit of the printed flag before charging. -/
lemma Primer.canonical (h : c.Primer v.w J v.N Y Z)
    (ticket : v.plan.ticket c.S.fee ≤ scale c.q * u.L ^ 4)
    (spec : SpecsV v.w J c.l s T) :
    tally c.critical.balance (c.printFlag v.N T Z) (-(2*C0)) (2*C0) ≤
      scale c.q * u.X ^ 41 := by
  have op := c.operator spec
  refine (c.exhibit v.w v.N v.w.gauge.ok v.dvd v.many
    (h.masked_print op.rat).stock (op.fresh h.fresh_work)).trans ?_
  refine (mul_le_mul_of_nonneg_left (output v h spec) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ticket) le_rfl)
    (by norm_num)).trans ?_
  money

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
