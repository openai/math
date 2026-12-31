module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Playback

import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-! # Budgets for recurrence coefficients -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Filter Real
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} {U : UFrame I}

namespace Playback
open _root_.NumberField Player

variable {m : Modem E} {n : ℕ} {S : Set Nat.Primes}

def price (A : ℕ) (p : Nat.Primes) (l : ℤ) :=
  max 2 (max
    (exp (((A * l.natAbs : ℕ) : ℝ) * logPrime p))
    (exp (((A * (l.natAbs+1) : ℕ) : ℝ) * (logPrime p) ^ (1.01:ℝ))))

lemma two_price (A p l) : 2 ≤ price A p l := le_max_left ..

variable {A : ℕ} {p : Nat.Primes} {l : ℤ}

lemma price_paid {x : m.θ.Local} {b : ℝ}
    (h : Inverse.PitchBound A p l (x:E)) (hb : price A p l ≤ b) : m.Paid b x := by
  have hz (σ : E →+* ℂ) : ‖σ x‖ ≤ b :=
    (h.bound σ).trans (((le_max_right ..).trans (le_max_right ..)).trans hb)
  refine ⟨⟨(two_price ..).trans hb,?_,?_⟩,?_⟩
  · intro w _
    simpa [w.norm_embedding_eq] using hz w.embedding
  · refine ⟨p.val ^ (A * (-l).toNat),pow_pos p.prop.pos _,?_,by push_cast; exact h.integral⟩

    have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.prop.pos
    calc
      _ ≤ (p.val : ℝ) ^ (A*l.natAbs) := by
        rw [Nat.cast_pow]
        exact pow_le_pow_right₀ hp (Nat.mul_le_mul_left _ (by omega))
      _ = exp (((A*l.natAbs : ℕ):ℝ) * logPrime p) := by
        rw [exp_nat_mul,logPrime,exp_log (zero_lt_one.trans_le hp)]
      _ ≤ _ := ((le_max_left ..).trans (le_max_right ..)).trans hb
  · have h := hz (Complex.ofRealHom.comp m.θ.r.σ)
    change ‖((m.θ.real x : ℝ) : ℂ)‖ ≤ _ at h
    simpa using h

variable {s : Scale} {c : Channel}

lemma price_tuned {x : m.θ.Local}
    (h : Inverse.PitchBound A p l (x:E)) (hb : price A p l ≤ c.budget s) :
    m.Tuned s c x :=
  price_paid h (hb.trans (by nlinarith [(two_price ..).trans hb]))

lemma unit_piece (s : Scale) (x : m.θ.Local) :
    IsUnit (m.lift s x) ∨ IsUnit (m.lift s (x-1)) := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (Inverse.toLocal m.θ.v x) with h|h
  · exact Or.inl (h.map (integers.reduce _ _))
  · have h' : IsUnit (Inverse.toLocal m.θ.v (x-1)) := by
      simpa using h.neg
    exact Or.inr (h'.map (integers.reduce _ _))

private lemma zero_paid (m : Modem E) {b : ℝ} (hb : 2 ≤ b) : m.Paid b 0 := by
  have hz : 0 ≤ b := by linarith
  have ho : 1 ≤ b := by linarith
  exact ⟨⟨hb,fun _ _ => by simpa using hz,
    ⟨1,by decide,by simpa,by simp [isIntegral_zero]⟩⟩,by simpa⟩

private lemma one_paid (m : Modem E) {b : ℝ} (hb : 2 ≤ b) : m.Paid b 1 := by
  have ho : 1 ≤ b := by linarith
  exact ⟨⟨hb,fun _ _ => by simpa using ho,
    ⟨1,by decide,by simpa,by simp [isIntegral_one]⟩⟩,by simpa⟩

private lemma minus_one {x : m.θ.Local}
    (h : m.Paid (c.budget s) x) : m.Tuned s c (x - 1) := by
  have hb := h.paid.two
  rw [Modem.Tuned,sq,sub_eq_add_neg]
  refine ⟨h.paid.add (one_paid m hb).paid.neg,?_⟩
  rw [map_add,map_neg,map_one]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg,abs_one]
  nlinarith [h.real]

lemma pieces {x : m.θ.Local}
    (h : Inverse.PitchBound A p l (x:E)) (hb : price A p l ≤ c.budget s) :
    ∃ y : Bool → m.θ.Local, ∑ j, y j = x ∧ (∀ j, m.Tuned s c (y j)) ∧
      ∀ j, m.lift s (y j) = 0 ∨ IsUnit (m.lift s (y j)) := by
  have h₂ : 2 ≤ c.budget s ^ 2 := by nlinarith [(two_price ..).trans hb]
  rcases unit_piece s x with hu|hu
  · refine ⟨fun b => cond b x 0, by simp, ?_, ?_⟩
    · rintro (_|_)
      · exact zero_paid m h₂
      · exact price_tuned h hb
    · rintro (_|_)
      · exact Or.inl (map_zero _)
      · exact Or.inr hu
  · refine ⟨fun b => cond b (x-1) 1, by simp, ?_, ?_⟩
    · rintro (_|_)
      · exact one_paid m h₂
      · exact minus_one (price_paid h hb)
    · rintro (_|_)
      · right; simp
      · exact Or.inr hu


structure Room (A n : ℕ) (s : Scale) : Prop where
  big : 1000 ≤ s.M
  late : n+2 ≤ s.m
  pressure (p : Nat.Primes) (hp : logPrime p ≤ s.M^79) :
    price A p 1 ≤ exp (s.M^83)
  low (p : Nat.Primes) (hp : logPrime p ≤ 2*s.M) :
    price A p (-2) ≤ Channel.sharp.budget s
  high (p : Nat.Primes) (hp : logPrime p ≤ s.M^76) :
    price A p (-2) ≤ Channel.broad.budget s
  shift (p : Nat.Primes) (hp : logPrime p ≤ s.M) (l : ℤ) (hl : |(l:ℝ)| ≤ 2*s.M^72) :
    price A p l ≤ Channel.broad.budget s

lemma prime_log (U : UFrame I) (p : I → Nat.Primes) :
    ∀ᶠ i in U.f, 0 < logPrime (p i) := Eventually.of_forall fun _ => logPrime_pos _

lemma eventually_imp (U : UFrame I) {p q : I → Prop}
    (h : (∀ᶠ i in U.f, p i) → ∀ᶠ i in U.f, q i) :
    ∀ᶠ i in U.f, p i → q i :=
  Ultrafilter.eventually_imp.mpr h

lemma room (A n : ℕ) (s : Frame U) : ∀ᶠ i in U.f, Room A n (s i) := by
  have big : ∀ᶠ i in U.f, 1000 ≤ (s i).M := by growth [s.huge]
  have late : ∀ᶠ i in U.f, n+2 ≤ (s i).m := by growth unfold [Scale.M] [s.huge]
  have pressure : ∀ᶠ i in U.f, ∀ p, logPrime p ≤ (s i).M^79 →
      price A p 1 ≤ exp ((s i).M^83) := by
    refine U.eventually_forall.mpr fun p => eventually_imp U fun hp => ?_
    simp only [price,Int.natAbs_one]
    growth [s.huge,hp,prime_log U p]
  have shift : ∀ᶠ i in U.f, ∀ p, logPrime p ≤ (s i).M →
      ∀ l : ℤ, |(l:ℝ)| ≤ 2*(s i).M^72 → price A p l ≤ Channel.broad.budget (s i) := by
    refine U.eventually_forall.mpr fun p => eventually_imp U fun hp =>
      U.eventually_forall.mpr fun l => eventually_imp U fun hl => ?_
    simp only [price,Channel.budget,Channel.near,Nat.cast_mul,Nat.cast_add,
      Nat.cast_natAbs]
    growth [s.huge,hp,hl,prime_log U p]
  have low : ∀ᶠ i in U.f, ∀ p, logPrime p ≤ 2*(s i).M →
      price A p (-2) ≤ Channel.sharp.budget (s i) := by
    refine U.eventually_forall.mpr fun p => eventually_imp U fun hp => ?_
    simp only [price,Channel.budget,Channel.near]
    growth [s.huge,hp,prime_log U p]
  have high : ∀ᶠ i in U.f, ∀ p, logPrime p ≤ (s i).M^76 →
      price A p (-2) ≤ Channel.broad.budget (s i) := by
    refine U.eventually_forall.mpr fun p => eventually_imp U fun hp => ?_
    simp only [price,Channel.budget,Channel.near]
    growth [s.huge,hp,prime_log U p]
  filter_upwards [big,late,pressure,low,high,shift] with i b l p x y z
  exact ⟨b,l,p,x,y,z⟩

end Playback
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
