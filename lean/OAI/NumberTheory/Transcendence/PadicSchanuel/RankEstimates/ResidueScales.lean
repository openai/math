module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets.Specialization
public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale.ExponentialBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.IntegralScale

/-!
# Choice of residue scales

A residue scale between the prescribed powers of the growth sequence absorbs
the errors in the polynomial encoding and the approximate arc relations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter LocalJets

variable {I : Type}

structure ResidueScale (c : GrowthScale I) (s : ℝ) (r : LogScale c.U) : Prop where
  mem : s ∈ c.interval
  lower (i) : c.k i ^ s ≤ r.height i
  upper (i) : r.height i ≤ c.k i

namespace ResidueScale

variable {c : GrowthScale I} {s d : ℝ} {r : LogScale c.U}

private lemma k_lower (h : s ∈ c.interval) (i) : c.k i ^ s ≤ c.k i := by
  have hle : s ≤ 1 := h.2.trans (sub_le_self _ (div_nonneg c.a_pos.le (by norm_num)))
  simpa only [Real.rpow_one] using c.kpow_mono i hle

lemma top (h : s ∈ c.interval) : ResidueScale c s c.ramp :=
  ⟨h, k_lower h, fun _ => le_rfl⟩

lemma bottom (h : s ∈ c.interval) (e : ∀ i, r.height i = c.k i ^ s) : ResidueScale c s r :=
  ⟨h, fun i => (e i).ge, fun i => (e i).le.trans (k_lower h i)⟩

variable (h : ResidueScale c s r)
include h

lemma pos : 0 < s :=
  lt_of_lt_of_le (by linarith only [c.a_lt]) h.mem.1

lemma margin : 1 - c.a / 2 < s :=
  lt_of_lt_of_le (by linarith only [c.a_pos]) h.mem.1

lemma hi : c.PowerLowerBound r.height s :=
  GrowthScale.powerLowerBound_of (.of_forall h.lower)

variable {A : Type*} {x : I → A} {z : I → ℂ} {b : ℝ}

lemma tiny [Norm A] (hd : 1 < d) (hx : ∀ᶠ i in c.U, ‖x i‖ ≤ Real.exp (-(c.k i ^ d))) :
    r.Tiny (seqGerm c.U x) := by
  rw [r.tiny_seqGerm]
  intro t ht
  filter_upwards [hx, c.ramp.pow_gap hd t] with i hi hg
  rw [Real.rpow_one] at hg
  rw [neg_mul]
  exact hi.trans (Real.exp_le_exp.mpr (neg_le_neg <|
    (mul_le_mul_of_nonneg_left (h.upper i) ht.le).trans hg))

lemma mild_bound [Norm A] (hb : 0 < b)
    (hx : ∀ᶠ i in c.U, ‖x i‖ ≤ Real.exp (b * c.k i ^ s)) : r.Mild (seqGerm c.U x) :=
  (r.mild_seqGerm _).mpr ⟨b, hb, hx.mono fun i hi =>
    hi.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.lower i) hb.le))⟩

lemma mild_rate [SeminormedAddCommGroup A] (hd : d < s) (hx : c.ExpRate x d) :
    r.Mild (seqGerm c.U x) :=
  (hx.toSub h.hi hd).toMild

lemma dom_bound (hb : 0 < b) (hz : ∀ᶠ i in c.U, ‖z i‖ ≤ Real.exp (b * c.k i ^ s)) :
    seqGerm c.U z ∈ (moderatePlace r).dom :=
  (mem_moderatePlace _).mpr (h.mild_bound hb hz)

lemma dom_rate (hd : d < s) (hz : c.ExpRate z d) : seqGerm c.U z ∈ (moderatePlace r).dom :=
  (mem_moderatePlace _).mpr (h.mild_rate hd hz)

lemma maps_zero (hd : 1 < d) (hz : ∀ᶠ i in c.U, ‖z i‖ ≤ Real.exp (-(c.k i ^ d))) :
    MapsSeq (moderatePlace r) z 0 :=
  (moderatePlace_maps_zero _).mpr (h.tiny hd hz)

lemma ne_zero {a : ModerateResidueField r} (hza : MapsSeq (moderatePlace r) z a) (hb : 0 < b)
    (hz : ∀ᶠ i in c.U, Real.exp (-(b * c.k i ^ s)) ≤ ‖z i‖) : a ≠ 0 := by
  apply hza.ne_zero
  · exact hz.mono fun _ hi => norm_pos_iff.mp ((Real.exp_pos _).trans_le hi)
  refine h.dom_bound hb (hz.mono fun i hi => ?_)
  rw [norm_inv]
  exact (inv_le_of_inv_le₀ (Real.exp_pos _) (by rwa [← Real.exp_neg]))

end ResidueScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
