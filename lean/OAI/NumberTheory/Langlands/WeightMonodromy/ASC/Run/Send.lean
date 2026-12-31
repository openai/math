module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Sensor
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Miss
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Ready.Fuel
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Glue
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Reweight
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.GaloisReciprocity.PaneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Send through lenses

From spark to sensor threshold estimate, then measurement estimate.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}

section

variable {A : Alphabet} {X Y Z U : Shape K}

theorem glue_hit {D : (F.slot X).Cut A} {V : (F.slot Y).Cut A} {D' : (F.slot Z).Cut A}
    (g : Glue D V D') (s : F.SlotLaw) (f : F.FocusLaw)
    {d : Shot} (on : d.On Z U) (W : (F.slot U).Cut A) :
    F.hit d D' W = F.hit d D W + F.hit d V W := by
  rw [f.hit_eq on (d.panes_left g.partition U), Fintype.sum_bool, s.res_refl]
  simp only [← g.res_left, ← g.res_right]
  rfl

end

namespace Ready

variable [Fintype K.G] (h : Ready k E q) {b c L : Plate} {D : (F.slot (b.X K .high)).Cut P.core}
include h

/-- Send hits, adding across cells. -/
theorem hits (f : Fuse k F P b D)
    (hc : Low k c) (pos : 0 < (c.X K .low).mass) (i : I) (t : ℝ) :
    let W := (sensor k F P c .low i).ge t
    (c.X K .low).mass * (F.len D * rk W) - (b.hi - b.lo) * (k.miss / k.ℓ) ≤
      ∑ p ∈ k.band, F.hit (shot p) (P.expand D) W := by
  intro W
  induction f with
  | start high empty =>
    apply le_trans _ (Finset.sum_nonneg fun _ _ => hit_nonneg ..)
    simp [Surface.len, empty]
  | @step b B d D D' _ cell high width u ext ih =>
    let V := (fuel k F P B).ge u
    have g := Glue.mk ext rfl rfl
    have e : F.len D' = F.len D + F.len V := g.len h.slot
    rw [width, add_mul, mul_div_cancel₀ _ h.l.ne', e, add_mul, mul_add, add_sub_add_comm]
    apply (add_le_add ih (h.cell_send i u t cell hc pos)).trans
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      (glue_hit (g.push _) h.slot h.focus (h.on high hc hp) W).symm.le

variable (sp : Spark k E b D L)
include sp

public theorem flame_low (hc : Low k c) (s : Side) : E.Flame D (c.X K s) :=
  h.law.flame (h.drive sp.high sp.fuse) (hc.off h.toTune h.sky sp.high)

/-- Send covariance at μ-ranking. -/
theorem μ_sensor (hc : Low k c) (i : I) (t : ℝ) :
    let Y := c.X K .low
    let W := (sensor k F P c .low i).ge t;
    -k.err ≤ Y.mass * ((E.full D Y).pair (.ind W) - F.len D * rk W) := by
  intro Y W
  let X := b.X K .high
  rcases Y.mass_nonneg.eq_or_lt with he|pos
  · rw [← he, zero_mul]
    exact neg_nonpos.mpr h.err.le
  have lt : c.lo < c.hi := lt_of_le_of_ne hc.le fun he => pos.ne' (by
    change (c.X K .low).thick.mass = 0
    rw [thick_mass hc.le (hc.age_pos h.toTune).le, he, sub_self, zero_mul])
  have star : Shot.Star (fun p : k.band => shot p.val) X (fun _ => Y) :=
    ⟨fun p => h.on sp.high hc p.property, Subtype.val_injective⟩
  have send := (h.flame_low sp hc .low).send rfl W _ star
  have len : X.thick.mass * lenν W ≤ k.a * (3*k.r) := by
    have bound : lenν W ≤ (c.X K .high).mass :=
      Side.mass_mono .high (h.slot.occ_le W)
    apply le_trans _ (mul_le_mul_of_nonneg_right (sp.high.μ (K := K) (s := .high) h.toTune) (by positivity [h.r]))
    exact mul_le_mul_of_nonneg_left (bound.trans (hc.ν h.toTune).2)
      (Side.mass_nonneg .low X.thick)
  have hit : Y.mass * (F.len D * rk W) - k.miss / k.ℓ ≤
      ∑ p : k.band, F.hit (shot p.val) (P.expand D) W := by
    rw [← Finset.attach_eq_univ, Finset.sum_attach k.band
      (fun p => F.hit (shot p) (P.expand D) W)]
    exact (sub_le_sub_left (mul_le_of_le_one_left (div_nonneg h.miss.le h.l.le)
      (sp.high.width.trans (by norm_num))) _).trans (h.hits sp.fuse hc pos i t)
  have e : Y.mass * (F.len D * rk W) - k.miss / k.ℓ ≤
      k.sensor + k.a * (3*k.r) + k.budget + Y.mass * (E.full D Y).pair (.ind W) := by
    apply EReal.coe_le_coe_iff.mp
    apply ((EReal.coe_le_coe hit).trans send).trans
    rw [EReal.coe_add, EReal.coe_add, EReal.coe_add]
    exact add_le_add (add_le_add (add_le_add (h.fee_sensor c i hc lt t)
      (EReal.coe_le_coe len)) sp.cheap) le_rfl
  unfold Knobs.err
  linarith only [e]

/-- By suffix reweighting the same estimate for ν. -/
theorem ν_sensor (hc : Low k c) (i : I) (t : ℝ) :
    let Y := c.X K .high
    let W := (sensor k F P c .high i).ge t;
    -(3*k.err) ≤ Y.mass * ((E.full D Y).pair (.ind W) - F.len D * rk W) := by
  have fl := h.flame_low sp hc .high
  apply reweight h.slot hc (Shape.mass_nonneg _) _ (Rack.run_inRange _ _ fl.range) _
  intro c' hc' m
  have off := hc'.off (s := .low) h.toTune h.sky sp.high
  have e : (F.res m).flag (E.react D (c.X K .high)) = E.react D (c'.X K .low) :=
    fl.crop m.starts off
  rw [Beam.flag_run, e, ← Beam.ge_flag, sensor, res_wind h.slot]
  exact h.μ_sensor sp hc' i t

/-- Integrated sensor estimate. -/
public theorem sent : Sent k E q D L := by
  intro i c
  have hc := h.low sp.cell i
  let Y := c.X K .high
  let T := E.full D Y
  let S := sensor k F P c .high i
  have my : k.mass ≤ Y.mass := h.mass_le sp.cell i
  have pos := h.mass.trans_le my
  have tm : T.mean = F.len D := by
    dsimp only [T]
    rw [Engine.full, Rack.mean_run]
    exact (h.flame_low sp hc .high).mean pos
  have a : -(2*k.r) ≤ 0 := neg_nonpos.mpr (by positivity [h.r])
  have m := mean_integral S (h.sensor_range ..) a (by positivity [h.r])
  have p := pair_integral T S (h.sensor_range ..) a (by positivity [h.r])
  rw [tm] at p
  rw [h.sensor_mean, Rack.rk_top, (h.slot.slot_rank _).mpr pos] at m
  have const := const_integral (a.trans (by positivity [h.r] : 0 ≤ 2*k.r)) (-(3*k.err))
  have e := const.mono ((p.sub (m.const_mul (F.len D))).const_mul Y.mass)
    (h.ν_sensor sp hc i)
  have bnd : -(Y.mass * k.loss) ≤ -(4*k.r * (3*k.err)) := by
    rw [neg_le_neg_iff]
    apply le_trans _ (mul_le_mul_of_nonneg_right my h.loss.le)
    rw [Knobs.loss, mul_div_cancel₀ _ h.mass.ne']
  apply le_of_mul_le_mul_left _ pos
  rw [mul_neg]
  apply bnd.trans
  change _ ≤ Y.mass * T.pair S.toScore
  linarith only [e]

end Ready

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
