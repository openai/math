module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ResidueScales
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.ArchimedeanReference
import OAI.NumberTheory.Transcendence.Arith.Local.Ax

/-!
# Units with subpower growth

A sequence that is eventually nonzero and satisfies two-sided subpower bounds
maps to a unit at the chosen residue scale. A finite-orbit argument provides
these bounds for the algebraic parameters used in the arc construction.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Calibration LocalJets Filter

variable {I : Type}

/-- A cheap unit for reading into active residues. -/
structure SubpowerUnit (c : GrowthScale I) (z : I → ℂ) : Prop where
  ne : ∀ᶠ i in c.U, z i ≠ 0
  sub : c.Sub (fun i => Real.log ‖z i‖)

namespace SubpowerUnit

variable {c : GrowthScale I} {z : I → ℂ} {s : ℝ} {r : LogScale c.U}

lemma inv (h : SubpowerUnit c z) : SubpowerUnit c (fun i => (z i)⁻¹) where
  ne := h.ne.mono fun _ => inv_ne_zero
  sub := by simpa only [norm_inv, Real.log_inv] using h.sub.neg

lemma rate (h : SubpowerUnit c z) : c.ExpRate z 0 :=
  GrowthScale.expRate_of_exp le_rfl h.sub
    (h.ne.mono fun _ hi => (Real.exp_log (norm_pos_iff.mpr hi)).symm.le)

lemma nonzero {x : ModerateResidueField r} (h : SubpowerUnit c z) (hr : ResidueScale c s r) (hx : MapsSeq (moderatePlace r) z x) :
    x ≠ 0 :=
  hx.ne_zero h.ne (hr.dom_rate hr.pos h.inv.rate)

end SubpowerUnit

lemma alg_sub (c : GrowthScale I) (σ : I → Places.Arch) (f : ℂ → ℝ)
    {tc : ℂ} (ht : IsAlgebraic ℚ tc) : c.Sub (fun i => f (σ i tc)) := by
  obtain ⟨x, hx⟩ := ((Arith.Local.finite_orbit_gal ht).image (fun z => ‖f z‖)).bddAbove
  exact c.sub_of_bounded x (.of_forall fun i => hx ⟨σ i tc, ⟨σ i, rfl⟩, rfl⟩)

variable [StateSpace.Facts] {p n L d : ℕ} [Fact p.Prime] {D : IntegralScale}
variable {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {A : Preset B}
variable {s : MeasurementStage (P.job d)} (F : Sprite A s)

lemma common_x (j) : SubpowerUnit s.clock (fun i => (F.torusCenters i).x false j) :=
  ⟨F.exists_regularSplit.mono fun _ h => h.ne false false false (.x j), F.b_sub j⟩

lemma common_t : SubpowerUnit s.clock (fun i => (F.torusCenters i).t false) :=
  ⟨F.exists_regularSplit.mono fun _ h => h.ne false false false .t,
    alg_sub s.clock F.σ (fun z => Real.log ‖z‖) B.tc_alg⟩

lemma ℓ_rate (arc v w : Bool) (q) :
    s.clock.ExpRate (fun i => (F.torusCenters i).ℓ arc v w q) 0 := by
  apply GrowthScale.Poly.expRate
  refine ⟨2, zero_lt_two, F.exists_regularSplit.mono fun i h => ?_⟩
  rw [Real.rpow_two]
  exact h.small arc v w q

lemma y_le (b : ℝ) {e : ℝ} (he : e < s.clock.a) (he0 : 0 ≤ e) :
    ∀ᶠ i in s.f.V, ‖F.y i‖ * b ≤ Real.exp (-(s.clock.k i ^ e)) := by
  rcases le_or_gt b 0 with hb | hb
  · exact .of_forall fun _ =>
      (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hb).trans (Real.exp_pos _).le
  have ht := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr B.t_ne) B.t_lt)
  have hi := ((s.clock.hasPowerOrder_const ht).mul (s.clock.rpow_hasPowerOrder s.clock.a)).hi
  rw [zero_add] at hi
  have lo := (s.clock.kpow_rate e).add_const (Real.log b) he0
  filter_upwards [F.y_norm, lo.vs hi he] with i hi hlo
  rw [hi, ← Real.log_le_log_iff (mul_pos (Real.exp_pos _) hb) (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' hb.ne', Real.log_exp, Real.log_exp]
  rw [neg_mul] at hlo
  linarith

lemma y_rate : s.clock.ExpRate F.y 0 := by
  refine (s.clock.expRate_const (1 : ℝ) le_rfl).of_bound ?_
  filter_upwards [y_le F 1 s.clock.a_pos le_rfl] with i hi
  rw [mul_one, Real.rpow_zero] at hi
  exact hi.trans (Real.exp_le_one_iff.mpr (by norm_num))

lemma t_rate (arc : Bool) : s.clock.ExpRate (fun i => (F.torusCenters i).t arc) 0 := by
  cases arc
  · exact (common_t F).rate
  · exact y_rate F

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
