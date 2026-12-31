module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Tempo.Timing
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Far bands

For a working band `b` at side `s`:
* activate in a far band (`fuel`) at the **same** side,
* compare through the head, a massive band at the opposite side.

Both auxiliary bands have tiny energy (and total pixel energy), since
they are far and even the large mass at the head is small compared
to exp(distance).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Tempo

open Real Tiles Tiles.Stage

variable (c : Tempo)

def flank (s : Side) (j : ℤ) : Band :=
  ⟨if s = .low then -c.horizon else c.horizon, 1/10, c.z j⟩

def fuel (s : Side) : Band := c.flank s (-10000000)

def head (s : Side) : Band := c.flank s.flip 20000000

@[simp] lemma mass_fuel (s : Side) : (c.fuel s).m = c.z (-10000000) := rfl
@[simp] lemma mass_head (s : Side) : (c.head s).m = c.z 20000000 := rfl

lemma flank_good (s : Side) (j) : (c.flank s j).Good :=
  ⟨by unfold flank; norm_num, le_rfl, c.z_pos _⟩

lemma fuel_good (s : Side) : (c.fuel s).Good := c.flank_good ..
lemma head_good (s : Side) : (c.head s).Good := c.flank_good ..

lemma other_flank (s : Side) (j) :
    (c.flank s j).other s = c.z (-1000000000) * c.z j := by
  have e : c.z (-1000000000) = exp (-c.horizon) := by
    rw [z_exp]; norm_num [horizon, M]
  rw [e]
  cases s <;> rfl

/-- The fuel band or a working band, viewed opposite the head. -/
structure Half (s : Side) (b : Band) : Prop where
  fits : FitsBand c.horizon b
  width : exp (-c.T) ≤ b.w
  lower : c.z (-10000000) ≤ b.m
  upper : b.m ≤ c.q
  vol : b.vol s ≤ c.q
  far : c.horizon / 2 ≤ Band.gap s b (c.head s)

variable {c} {s : Side} {b : Band}

namespace Big
variable (h : c.Big)
include h

lemma far : 10 * c.T ≤ c.horizon := by
  tropical unfold [horizon, M] [h.start, h.Tpos]

lemma Hpos : 0 < c.horizon := h.Tpos.trans_le h.horizon_top

lemma width : exp (-c.T) ≤ 1/10 := by
  rw [exp_neg]; tropical [h.stock]

lemma head_fits (s : Side) : FitsBand c.horizon (c.head s) where
  toGood := c.head_good s
  time := by cases s <;> simp [head, flank, abs_of_pos h.Hpos]
  mass := by
    rw [mass_head, z_exp, log_exp]
    push_cast
    have := h.Tpos
    rw [abs_of_nonneg (by unfold M; positivity)]
    tropical unfold [horizon, M] [h.Tpos, h.start]
  width := (exp_le_exp.mpr (neg_le_neg h.horizon_top)).trans h.width

lemma fuel_fits (s : Side) : FitsBand c.horizon (c.fuel s) where
  toGood := c.fuel_good s
  time := by cases s <;> simp [fuel, flank, abs_of_pos h.Hpos]
  mass := by
    rw [mass_fuel, z_exp, log_exp]; push_cast
    have := h.Tpos
    rw [neg_mul, abs_neg, abs_of_nonneg (by unfold M; positivity)]
    tropical unfold [horizon, M] [h.Tpos, h.start]
  width := (h.head_fits s).width

lemma fuel_other (s : Side) : (c.fuel s).other s ≤ c.z (-900000000) := by
  rw [fuel, other_flank]; tropical unfold [z] [h.q_one]

lemma head_other (s : Side) : (c.head s).other s.flip ≤ c.z (-900000000) := by
  rw [head, other_flank]; tropical unfold [z] [h.q_one]

lemma half_work (s : Side) (hb : FitsBand c.T b) : c.Half s b where
  fits := h.fits hb
  width := hb.width
  lower := by tropical unfold [z] [mass_bnd hb, h.q_one, h.exp_q]
  upper := (mass_bnd hb).2.trans h.exp_q
  vol := (h.vol_bnd hb s).2
  far := by
    cases s <;> simp [Band.gap, head, flank] <;>
      linarith only [abs_le.mp hb.time, h.far, h.Tpos]

lemma half_fuel (s : Side) : c.Half s (c.fuel s) where
  fits := h.fuel_fits s
  width := h.width
  lower := le_rfl
  upper := by rw [mass_fuel]; tropical unfold [z] [h.q_one]
  vol := by
    rw [Band.vol, mass_fuel]
    tropical unfold [z] [h.q_one, h.fuel_other s]
  far := by cases s <;> simp [Band.gap, fuel, head, flank] <;> linarith [h.Hpos]

lemma apart_flank (hb : FitsBand c.T b) (s : Side) (j : ℤ) :
    Disjoint b.times (c.flank s j).times := by
  refine Set.disjoint_left.mpr ?_
  rintro t ⟨lt, le⟩ ⟨lt', le'⟩
  cases s <;> simp [flank] at lt' le' <;>
    linarith only [lt, le, lt', le', abs_le.mp hb.time, h.far, h.T_one, hb.ws]

lemma apart (hb : c.Half s b) : Disjoint b.times (c.head s).times := by
  refine Set.disjoint_left.mpr ?_
  rintro t ⟨lt, le⟩ ⟨lt', le'⟩
  have w := (c.head_good s).ws
  have e := hb.far
  cases s <;> rw [Band.gap] at e <;>
    linarith only [lt, le, lt', le', e, hb.fits.ws, w, h.far, h.T_one]

lemma prime_gap (hb : c.Half s b) : c.M + 1 ≤ Band.gap s b (c.head s) := by
  tropical [h.stock, h.far, hb.far]

lemma error (hb : c.Half s b) :
    exp (-(Band.gap s b (c.head s)) / 3) / (b.w * (c.head s).w) ≤ c.z (-100000000) := by
  have e : exp (-(Band.gap s b (c.head s)) / 3) ≤ c.z (-150000000) := by
    rw [z_exp, exp_le_exp, neg_div]
    push_cast; rw [neg_mul, neg_le_neg_iff]
    tropical unfold [horizon, M] [hb.far, h.stock]
  change _ / (b.w * (1/10)) ≤ _
  tropical unfold [z] [e, w_inv hb.width, hb.fits.wp, h.stock]

lemma fuel_bills (s : Side) :
    (c.fuel s).cost s c.m ≤ c.z (-800000000) ∧
    (c.fuel s).cost s c.m c.P ≤ c.z (-800000000) := by
  have h0 : 0 ≤ c.P := zero_le_one.trans h.P_one
  have q := c.rate_mono (c.fuel_good s) le_rfl h0
  have a := h.rate_P (h.half_fuel s).width
  constructor <;>
    rw [cost_eq, Band.vol, mass_fuel] <;>
    tropical unfold [z] [q, a, h.q_one, h.fuel_other s, (c.fuel_good s).other_pos s]

lemma head_bills (s : Side) :
    (c.head s).cost s.flip c.m ≤ c.z (-800000000) ∧
    (c.head s).cost s.flip c.m c.P ≤ c.z (-800000000) := by
  have h0 : 0 ≤ c.P := zero_le_one.trans h.P_one
  have q := c.rate_mono (c.head_good s) le_rfl h0
  have a := h.rate_P (b := c.head s) h.width
  constructor <;>
    rw [cost_eq, Band.vol, mass_head] <;>
    tropical unfold [z] [q, a, h.q_one, h.head_other s, (c.head_good s).other_pos s.flip]

end Big
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Tempo

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Frame

open Real Tiles

variable {c : Tempo} {K : Sky} {S : Static} {f : Frame c K}
variable {F : Surface K S} {C : Climate S}

private lemma covers_exists (t : ℝ)
    (h : ∀ q : Nat.Primes, t - 1 ≤ log q.val → K.good q) :
    ∃ P, Covers K P t := by
  let s : Set Nat.Primes := {q | log q.val ∈ Set.Icc (t-1) (t+1)}
  have e : s.Finite := by
    refine ((Set.finite_Iic ⌊exp (t+1)⌋₊).preimage
      (Subtype.val_injective (p := Nat.Prime)).injOn).subset ?_
    rintro q ⟨-, hq⟩
    exact Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast q.property.pos)).mp hq)
  exact ⟨e.toFinset, fun q hq => h q (e.mem_toFinset.mp hq).1,
    fun _ hq => e.mem_toFinset.mpr hq⟩

/-- Pooled shot family from a band opposite the head. -/
lemma Good.spray (hg : f.Good F C) (h : c.Big) {s : Side} {b : Band}
    (hb : c.Half s b) :
    ∃ P ε, (∀ q ∈ P, K.good q) ∧ Shot.Spray (spray s P) K ∧
      0 ≤ ε ∧ ε ≤ c.z (-100000000) ∧
      Balanced F (spray s P) (f.X s b) (f.X s.flip (c.head s))
        (b.m * (c.head s).m) ε := by
  have hfar : c.m + 1 ≤ Band.gap s b (c.head s) := h.prime_gap hb
  obtain ⟨P, hP⟩ := covers_exists (Band.gap s b (c.head s))
    (fun q hq => hg.primes q (by linarith))
  refine ⟨P, _, hP.good, hP.spray s, ?_, h.error hb,
    hg.pooled.pooled s hb.fits.toGood (c.head_good s) P hP (by linarith)⟩
  exact div_nonneg (exp_pos _).le (mul_nonneg hb.fits.wp.le (c.head_good s).wp.le)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Frame
