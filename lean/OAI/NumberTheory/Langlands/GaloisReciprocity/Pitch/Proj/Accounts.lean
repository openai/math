module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Layout
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Arena
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PanelCharges
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Mesh fee estimates on either panel

Acts (by pixel-dependent gates) are cheap up to the partition overhead;
and on the high side we can pay the finer overhead of the sampler grid.
On the low side mesh fees are even negligible relative to the product
of low mass with sample mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

open Filter

variable {s : Scale} {g : Geo} {H L : Box} {G r R M : ℝ} {A B : Alphabet}

abbrev upper (g : Geo) (H : Box) := g.box .high H

abbrev lower (g : Geo) (L : Box) := g.box .low L

lemma pay_le_toll {S : Static} {X : Screen S} (f : Fee X)
    (F : X.Flag A) (hM : 0 ≤ M) : f.pay F ≤ f.toll M F :=
  le_add_of_nonneg_right (EReal.coe_nonneg.mpr (mul_nonneg hM f.total_nonneg))

lemma overhead_le {K : Sky} {X : Shape K} {ι : Type} [Fintype ι] {Y : ι → Shape K}
    (hp : X.Partition Y) {e : ℝ}
    (hsum : ∑ i, (Y i).energy ≤ e) (hm : X.mass * X.otherMass ≤ e) :
    X.overhead Y ≤ 2 * e := by
  rw [Shape.overhead, Finset.sum_add_distrib]
  linarith [hp.sum_spread_le, X.energy_nonneg]

/-- Fee account at a pixelized slot. -/
structure Account (g : Geo) (X : Shape g.K) (e : ℝ) : Prop where
  reg : X.Regular
  energy : X.energy ≤ e
  prod : X.mass * X.otherMass ≤ e
  cells (i) : (g.C.cell X i).Regular
  sum : ∑ i, (g.C.cell X i).energy ≤ e

namespace Account

variable {X : Shape g.K} {e : ℝ}

lemma at_box (hb : g.C.Budget s G) (b : Box) (side : Side) (hm : s.Mini b.band)
    (he : G * b.mass * b.age * b.band.lower ≤ e)
    (hp : (g.box side b).mass * (g.box side b).otherMass ≤ e) :
    Account g (g.box side b) e :=
  ⟨(hb.atBox _ hm.1).1, (hb.atBox _ hm.1).2.trans he, hp,
    (hb.cellsAt _ hm.1).1, (hb.cellsAt _ hm.1).2.trans he⟩

variable (h : Account g X e)
include h

lemma total (hf : g.F.Sound) : (g.F.fee X).total ≤ e := by
  rw [hf.fee_total h.reg]
  exact h.energy

lemma nonneg : 0 ≤ e := X.energy_nonneg.trans h.energy

lemma friendly (hf : g.F.Sound) : Friendly (Arena.slot g X) (g.F.fee X) (5*e) where
  pay_draw F M hM hF := (pay_le_toll _ _ hM.le).trans <| by
    refine (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.toll_draw hf.toSlotLaw h.reg h.cells (by linarith) hF).trans ?_
    rw [EReal.coe_le_coe_iff]
    calc
      _ ≤ (M + M) * (e + e) :=
        mul_le_mul_of_nonneg_left (add_le_add h.sum h.prod) (by positivity)
      _ ≤ _ := by linarith [mul_nonneg h.nonneg hM.le]
  pay_act k x M hM hx := (pay_le_toll _ _ hM.le).trans <| by
    have hs := g.scene_sound hf.toSlotLaw X
    have hp := g.C.partition X
    refine (hf.toSlotLaw.toll_relabel_le hp h.reg h.cells (by linarith) hx
      (hs.act_inRange k hx) (fun i => (k i).port) (hs.res_act k x)).trans ?_
    rw [Fee.toll, add_assoc, ← EReal.coe_add]
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    calc
      _ ≤ M * e + (M + M) * (2 * e) := add_le_add
        (mul_le_mul_of_nonneg_left (h.total hf) hM.le)
        (mul_le_mul_of_nonneg_left (overhead_le hp h.sum h.prod) (by positivity))
      _ = _ := by ring

end Account

namespace Dial

variable (h : Dial s g H G r R M)
include h

lemma high_account : Account g (upper g H) (G * H.moment) := by
  refine Account.at_box h.budget H .high h.high.mini h.energy ?_
  rw [Geo.box, box_high_mass, box_high_otherMass, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.mass.trans h.mesh) H.moment_pos.le

lemma low_account (hl : s.Low L) :
    Account g (lower g L) (G * L.mass * (2*s.c^2)) := by
  refine Account.at_box h.budget L .low hl.mini (h.energy_low hl) ?_
  rw [Geo.box, box_low_mass, box_low_otherMass, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (moment_low hl) L.mass_pos.le).trans
    (le_mul_of_one_le_left (mul_nonneg L.mass_pos.le (by positivity)) h.mesh)

lemma low_active (hl : s.Low L) : (lower g L).Active :=
  ⟨(h.low_account hl).reg, box_mass_pos ..⟩

lemma two_c_sq {k μ : ℝ} (hk : 4*k ≤ 1000 * M^3) (hk' : 0 ≤ k) (hμ : s.c / 2 ≤ μ) :
    k * (2*s.c^2) ≤ δ s ^ 4 * μ := calc
  _ = 4*k * s.c * (s.c/2) := by ring
  _ ≤ δ s ^ 4 * (s.c/2) :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h.c_small (by positivity)).trans (h.small_of hk))
      (by have := s.c_pos; positivity)
  _ ≤ _ := mul_le_mul_of_nonneg_left hμ (by positivity)

lemma cube : M ≤ M^3 := le_self_pow₀ h.big (by decide)

lemma energy_aim (hl : s.Low L) {μ} (hμ : s.c / 2 ≤ μ) :
    (lower g L).energy ≤ δ s ^ 4 * μ * (lower g L).mass := by
  apply (h.low_account hl).energy.trans
  rw [lower, Geo.box, box_low_mass, mul_right_comm G]
  exact mul_le_mul_of_nonneg_right (h.two_c_sq (by linarith [h.cube, h.large_G, h.big])
    h.g0 hμ) L.mass_pos.le

lemma small_aim (hl : s.Low L) {μ} (hμ : s.c / 2 ≤ μ) :
    (lower g L).otherMass ≤ δ s ^ 4 * μ := by
  rw [lower, Geo.box, box_low_otherMass]
  apply (moment_low hl).trans
  simpa using h.two_c_sq (k := 1) (by linarith [h.cube, h.big]) zero_le_one hμ

/-- Compare to low slot mass. -/
lemma low_slack (hl : s.Low L) : 1000 * M^3 ≤ δ s ^ 4 * L.mass := by
  apply le_of_mul_le_mul_right _ s.d_pos
  rw [mul_assoc (δ s ^ 4)]
  exact h.slack.trans (le_mul_of_one_le_right (by positivity) (h.mass_low hl))

lemma large_aim (hl : s.Low L) : M ≤ δ s ^ 4 * (lower g L).mass := by
  rw [lower, Geo.box, box_low_mass]
  linarith [h.cube, h.big, h.low_slack hl]

lemma rate_bound {μ} (hμ : s.c / 2 ≤ μ) :
    |2 * M / (μ * (lower g L).mass) * (5 * (G * L.mass * (2*s.c^2)))| ≤ δ s ^ 4 := by
  have := L.mass_pos
  have hu : 0 < μ := lt_of_lt_of_le (by linarith [s.c_pos]) hμ
  have := h.g0
  have := h.mpos
  rw [lower, Geo.box, box_low_mass, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  calc
    _ = (10 * M * G * (2*s.c^2)) * L.mass := by ring
    _ ≤ (δ s ^ 4 * μ) * L.mass := by
      apply mul_le_mul_of_nonneg_right (h.two_c_sq _ (by positivity) hμ) L.mass_pos.le
      have : M^2 ≤ M^3 := pow_le_pow_right₀ h.big (by decide)
      nlinarith [h.large_G]
    _ = _ := by ring

/-- Enter the sampler with a margin of ten mesh-units. Cover grid overhead
and the additive slack in the sample fuel budget. -/
lemma ready (hf : g.F.Sound) {c : Canvas g H} (hc : c.Fit s (δ s))
    {x : (g.F.slot (upper g H)).Flag A} (hx : x.InRange (-M) M)
    (hp : (g.F.fee (upper g H)).pay x ≤ ↑(2*M * ((M - 10*G) * H.moment))) :
    c.Ready M x s (δ s) where
  toFit := hc
  radius := h.mpos
  range := hx
  toll_nonneg i := Fee.toll_nonneg _ ((c.proj i).flag_inRange hx)
  gap := h.gap
  sum_le := by
    have a := h.high_account
    have b := h.budget H h.high.mini.1 c.cut
      (hc.limit.trans (by linarith [h.mesh_limit])) c.cell
      (fun i => (c.grid.block i).piece g.C) c.grid.disjoint
    have := h.mpos
    refine (hf.toSlotLaw.toll_proj_le c.grid.partition a.reg hc.reg (by linarith) hx).trans ?_
    rw [Fee.toll]
    apply (add_le_add (add_le_add hp (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_left (a.total hf) h.mpos.le)))
      (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left
        (overhead_le c.grid.partition (b.2.trans h.energy) a.prod) (by positivity)))).trans
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [mul_nonneg (mul_nonneg h.mpos.le H.moment_pos.le)
      (show 0 ≤ 15 * G - 6 by linarith [h.mesh])]

lemma buffer : R + 5*r + 90*G ≤ M := by
  rw [h.new, raise]
  linarith [h.g0, h.pos]

lemma ready_static (hf : g.F.Sound) {c : Canvas g H} (hc : c.Fit s (δ s))
    {x : g.S.Flag A} (hx : x.InRange (-M) M) :
    c.Ready M ((g.F.slot (upper g H)).play x) s (δ s) := by
  apply h.ready hf hc (Screen.play_inRange _ hx)
  apply (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.play _ hx).trans
  rw [EReal.coe_le_coe_iff]
  calc
    _ ≤ M * (G * H.moment) :=
      mul_le_mul_of_nonneg_left (h.high_account.total hf) h.mpos.le
    _ = 2*M * (G/2 * H.moment) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith [h.base, h.buffer, h.g0, h.pos]) H.moment_pos.le)
      (by linarith [h.mpos])

end Dial

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
