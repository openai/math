module

public import OAI.NumberTheory.ShaAV.Seed.SecBasic
public import OAI.NumberTheory.ShaFiniteness.Pad.Iso

/-!
# Rounding sections with pointwise error control

A wrapper for `SF.section_target`. Adapted in part from `ShaFiniteness.Seed.Prescribe`.
-/

@[expose] public section
noncomputable section

namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Module

variable {X : AV} [MetricKit] [X.Standard] [X.Algebraic]
variable {act : AutC → X → X} {K : Amb} [NumberField K] {B : ℝ} {n l : ℕ}

/-- Combine local targets at places over S. The error at a point is bounded
by the precision times a bound at that point for all the generators.
Thus, for example, deep divisibility of the generators in certain disks
gives deep divisibility of the error there. -/
theorem round
    (hm : ∀ g, Fixes g K → ∀ w v : World, (∀ z, v.v (g z) = w.v z) →
      ∀ x, X.meter n l v (act g x) = X.meter n l w x)
    (s : Set (X → ℂ)) (hs : X.sec n l ≤ Submodule.span ℂ s)
    (hb : ∀ b ∈ s, X.SmallSec n l act K B b)
    (S : Finset Nat.Primes) (prec : Nat.Primes → ℕ)
    (t : ∀ p : Nat.Primes, Pad p → X → ℂ)
    (ht : ∀ p ∈ S, ∀ e, IsRep K e → t p e ∈ X.sec n l ∧
      Covariant act (K ⊔ padQ e) (t p e) ∧ ∀ x, X.fee n l (.fin e) (t p e) x ≤ 1) :
    ∃ f, X.SmallSec n l act K
      (B + log (finrank ℂ (X.sec n l)) + adelicCost K + ∑ p ∈ S, prec p * log p.val) f ∧
      ∀ p ∈ S, ∀ e, IsRep K e → ∀ x {r : ℝ}, 0 ≤ r →
        (∀ b ∈ s, X.fee n l (.fin e) b x ≤ r) →
        X.fee n l (.fin e) (f - t p e) x ≤ (p.val : ℝ)⁻¹ ^ prec p * r := by
  have sp := hs.antisymm (Submodule.span_le.mpr (fun b h => (hb b h).mem))
  obtain ⟨f, hf, cov, err, out, arch⟩ := section_target act (X.sec n l) K s sp.symm
    (fun b h => (hb b h).cov) S prec t
    (fun p hp e he => ⟨(ht p hp e he).1, (ht p hp e he).2.1⟩)
  refine ⟨f, ⟨hf, cov, ?_⟩, fun p hp e he x _ hr h =>
    err p hp e he x (X.meter_pos ..).le hr h⟩
  intro w x
  cases w with
  | inf e =>
    refine (arch e x (X.meter_pos ..).le (exp_pos B).le (fun b h => (hb b h).arch e x)).trans ?_
    rw [← exp_add, add_comm _ B, ← add_assoc, ← add_assoc]
    exact le_rfl
  | @fin p e =>
    change _ ≤ exp 0
    rw [exp_zero]
    by_cases hp : p ∈ S
    swap
    · exact out p hp e x (X.meter_pos ..).le zero_le_one (fun b h => (hb b h).fin e x)
    obtain ⟨d, hd, g, hg, he⟩ := toRep K e
    have move : X.fee n l (.fin d) f (act g x) = X.fee n l (.fin e) f x := by
      rw [fee, fee, hm g hg (.fin e) (.fin d) he, cov g hg]
      exact congrArg (· * _) (he _)
    rw [← move, ← sub_add_cancel f (t p d)]
    refine (X.fee_add_le ..).trans <| max_le ?_ ((ht p hp d hd).2.2 _)
    refine (err p hp d hd _ (X.meter_pos ..).le zero_le_one
      (fun b h => (hb b h).fin d _)).trans ?_
    rw [mul_one]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast p.prop.one_le))

/-- Local target in the unit ball. -/
def Target {p : Nat.Primes} (X : AV) (n l : ℕ) (act : AutC → X → X) (K : Amb)
    (e : Pad p) (a : X → ℂ) : Prop :=
  a ∈ X.sec n l ∧ Covariant act (K ⊔ padQ e) a ∧ ∀ x, X.fee n l (.fin e) a x ≤ 1

/-- Approximation error is small relative to generating sections. -/
def Near {p : Nat.Primes} (X : AV) (n l : ℕ) (s : Set (X → ℂ)) (e : Pad p)
    (f a : X → ℂ) : Prop :=
  ∀ x {r : ℝ}, 0 ≤ r → (∀ b ∈ s, X.fee n l (.fin e) b x ≤ r) →
    X.fee n l (.fin e) (f - a) x ≤ (p.val : ℝ)⁻¹ ^ 2 * r

omit [MetricKit] [X.Standard] [X.Algebraic] [NumberField K] in
lemma Near.uniform {p : Nat.Primes} {s : Set (X → ℂ)} {e : Pad p} {f a : X → ℂ}
    (h : X.Near n l s e f a) (hb : ∀ b ∈ s, X.SmallSec n l act K B b) (x : X) :
    X.fee n l (.fin e) (f - a) x ≤ (p.val : ℝ)⁻¹ ^ 2 := by
  rw [← mul_one ((p.val : ℝ)⁻¹ ^ 2)]
  exact h x zero_le_one (fun b hm => (hb b hm).fin e x)

theorem round_pair
    (hm : ∀ g, Fixes g K → ∀ w v : World, (∀ z, v.v (g z) = w.v z) →
      ∀ x, X.meter n l v (act g x) = X.meter n l w x)
    (s : Set (X → ℂ)) (hs : X.sec n l ≤ Submodule.span ℂ s)
    (hb : ∀ b ∈ s, X.SmallSec n l act K B b)
    {p q : Nat.Primes} (hpq : p ≠ q)
    (a : Pad p → X → ℂ) (b : Pad q → X → ℂ)
    (ha : ∀ e, X.Target n l act K e (a e)) (hc : ∀ e, X.Target n l act K e (b e)) :
    ∃ f, X.SmallSec n l act K
      (B + log (finrank ℂ (X.sec n l)) + adelicCost K + (2 * log p.val + 2 * log q.val)) f ∧
      (∀ e, IsRep K e → X.Near n l s e f (a e)) ∧
      (∀ e, IsRep K e → X.Near n l s e f (b e)) := by
  let t := Function.update (Function.update (fun r (_ : Pad r) (_ : X) => (0 : ℂ)) p a) q b
  have tp : t p = a := by simp [t, hpq]
  have tq : t q = b := by simp [t]
  obtain ⟨f, hf, h⟩ := round hm s hs hb {p,q} (fun _ => 2) t <| by
    intro r hr e _
    rcases Finset.mem_insert.mp hr with h|h
    · subst r
      rw [tp]
      exact ha e
    · obtain rfl := Finset.mem_singleton.mp h
      rw [tq]
      exact hc e
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa only [Finset.sum_pair hpq, Nat.cast_ofNat] using hf
  · rw [← tp]
    exact h p (by simp)
  · rw [← tq]
    exact h q (by simp)

end SAV.AV
