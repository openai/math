module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Inertia
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Coeff
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Reentry
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Prefix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Slots

/-!
# Detect the first pitch by two single legs

The PairApex length calculation is on the emitter side; we use only inclusion and
disjointness so get pointwise claims for any sector evaluation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Jet Price Arith _root_.MeasureTheory Set

variable {B : Base} {F : GField} {L : ℝ} {t : Tape B.P L} {p : Nat.Primes}

/-- Overlap of the two legs. If zero (resp. full), zero (resp. positive)
survives specialization from sector to evaluation. -/
def Live (l : t.Label F.G) (e : B.P.Eval p) : Prop :=
  ∀ w, 0 ≤ w →
    ∃ m, PairApex 1 (logPrime p) (coeff (B.sector p e F)) (Fits w) m ∧
      ∀ d, 0 < d → ∀ f g : Profile F.G, f.mass ≤ w → 0 < f.mass →
        (m d f g ≤ 0 → contact l e w d f g = 0) ∧
        (d * f.mass ≤ m d f g → 0 < contact l e w d f g)

private theorem positive {a ℓ : ℝ} (h : 0 < ℓ) (g : F.G) {b : ℝ} (hb : 0 < b) :
    0 < (leg a ℓ g b).mass := by
  rw [leg, Profile.colored, Profile.mass_bar, add_sub_cancel_left, max_eq_left h.le,
    max_eq_left hb.le]
  refine mul_pos (mul_pos h (ENNReal.toReal_pos ?_ (measure_ne_top _ _))) hb
  exact ((isOpen_discrete _).measure_pos _ (singleton_nonempty g)).ne'

private theorem singleton {a ℓ b : ℝ} {g : F.G} {z}
    (hz : z ∈ tsupport (leg a ℓ g b)) : z.2 = g := by
  refine closure_minimal ?_ (isClosed_eq continuous_snd continuous_const) hz
  intro y hy
  by_contra h
  exact hy (Profile.bar_notMem .of_discrete _ (fun k => h k.2))

private theorem turn (g : F.G) (x ℓ : ℝ) :
    (leg 0 ℓ (1 : F.G) 1).right (Multiplicative.ofAdd x,g) =
      leg (0+x) ℓ g 1 := by
  ext z
  classical
  simp [leg, Profile.colored, Profile.coe_bar, indicator, ← sub_eq_add_neg,
    lt_sub_iff_add_lt, add_comm ℓ x, mul_inv_eq_one]

variable [Ambient B.R] [EvalRank] [SpCylAPI] [SetupAPI] [MotionAPI] [CoreAPI]

theorem first_pitch {l : t.Label F.G} {e : B.P.Eval p}
    (phase : l.Phase (B.artin F)) (full : t.Full) (hp : p ∈ t.uses) (live : Live l e)
    (g : F.G) :
    g ∈ slice (tangent (B.artin F) p e) p 1 ↔ Matched (B.sector p e F) 1 1 g := by
  have mo := MotionAPI.motion phase.jetSetup full
  have ht := phase.tape
  have hl := phase.label
  let x : ℝ := ((1 : ℤ) : ℝ) * logPrime p
  let ℓ := min L (logPrime p)
  have h : 0 < ℓ := lt_min ht.pos (logPrime_pos p)
  let box (a b : ℝ) (hb : 0 < b) : Box L :=
    ⟨⟨a,a+ℓ,by simpa, by simp [ℓ]⟩,b,hb⟩
  let A := box 0 1 zero_lt_one
  let B₁ := box (0+x) 1 zero_lt_one
  let B₂ := box (0+x) 2 zero_lt_two
  let f := leg 0 ℓ (1:F.G) 1
  let f' := leg (0+x) ℓ g 1
  let f'' := leg (0+x) ℓ g 2
  have fa : f ≤ A.profile := Box.bar_le_profile (B := A) (measurableSet_singleton (1:F.G))
  have fb : f'' ≤ B₂.profile := Box.bar_le_profile (B := B₂) (measurableSet_singleton g)
  have ha : 0 < f.mass := positive h _ zero_lt_one
  obtain ⟨C,w₀,d,r₀⟩ := Range.exists_common (p := p) (A := A) (B := B₂)
    (j := 1) zero_lt_one (by ext <;> simp [A,B₂,box,x,add_comm ℓ])
  let w := max (max w₀ f.mass) (max f''.mass (f+f').mass)
  have bounds : (w₀ ≤ w ∧ f.mass ≤ w) ∧ (f''.mass ≤ w ∧ (f+f').mass ≤ w) := by
    simpa only [max_le_iff] using (show max (max w₀ f.mass) (max f''.mass _) ≤ w from le_rfl)
  have r := r₀.wider bounds.1.1
  obtain ⟨m,apex,relay⟩ := live _ r.width.le
  constructor
  · intro hz
    by_contra off
    have hb : f' ≤ B₂.profile :=
      (show f' ≤ B₁.profile from Box.bar_le_profile (B := B₁) (measurableSet_singleton g)).trans
        (Box.profile_mono ⟨le_rfl, one_le_two⟩)
    have pos : 0 < contact l e w d f f' := by
      apply contact_pos ht hl hp e r hb (positive h _ zero_lt_one)
      have fix := mo.kernel hp hz r.width.le f
      rw [turn] at fix
      exact le_antisymm ((e.tanGap_le_tanDist ..).trans_eq fix) (e.tanGap_nonneg ..)
    apply pos.ne'
    apply (relay _ r.duration f f' bounds.1.2 ha).1
    have hi := apex.aligned 0 ℓ 1 g 1 1 1 h (min_le_right ..)
      (.inl one_ne_zero) zero_le_one zero_le_one 0 .zero
    rw [zero_add,zero_add f', coeff_off off] at hi
    simpa [f, f', x] using hi bounds.2.2 d r.duration.le
  · intro hm
    have dp := apex.depth 0 ℓ 1 g 1 1 2 h (min_le_right ..) (.inl one_ne_zero)
      zero_le_one one_le_two 0 .zero
    rw [zero_add,zero_add,Real.exp_zero,one_mul,hm.coeff_pos_shift zero_lt_one,
      show (2 : ℝ)-1 = 1 by norm_num,one_mul] at dp
    let v := B.sector p e F
    let d' := min d (logPrime v.p / v.ramIdx ℚ)
    have hd : 0 < d' := lt_min r.duration
      (div_pos (logPrime_pos _) (Nat.cast_pos.mpr (v.ramIdx_pos _)))
    have pos : 0 < contact l e w d' f f'' := by
      apply (relay _ hd f f'' bounds.1.2 ha).2
      simpa [f, f'', x] using dp bounds.1.2 bounds.2.1 d' hd.le (min_le_right ..)
    have pos' : 0 < mixed l e w d 0 f 0 f'' := by
      have z := contact_zero ht hl hp e r.width.le d
      rw [mixed, z, z, contact_comm l e w d f 0,z,sub_zero,sub_zero,sub_zero]
      refine pos.trans_le ?_
      have := ht.places.spec hp
      rw [contact_gap, contact_gap]
      exact suffix_shorter _ _ _ _ _ (neg_le_neg (min_le_left ..)) (neg_nonpos.mpr hd.le)
    have mx := (reentry phase hp mo phase.jetSetup.good.sample.action e).2 r
    have q := (mx.increments (f := 0) (g := 0) bot_le fa bot_le fb).2 pos'
    rw [tsub_zero,tsub_zero] at q
    obtain ⟨k,hk,z,hz,hz'⟩ := q
    have hkg : z.2 * k = g := singleton hz'
    rwa [← hkg,singleton hz,one_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
