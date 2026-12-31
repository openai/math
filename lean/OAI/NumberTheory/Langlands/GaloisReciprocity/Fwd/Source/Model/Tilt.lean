module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Tariff
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Amplitude reweighting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate
open Real Packet

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

variable (m : Model ℓ)

def HasTrace (p : Nat.Primes) (j : ℤ) (r : m.E) :=
  m.E.emb r = ((m.L p).map fun z ↦ (m.b p * z) ^ j).sum

lemma HasTrace.eval {p j r} (h : m.HasTrace p j r) :
    m.α r = m.σ (m.b p ^ j) * (m.n * m.s.rho p j) := by
  change m.σ (m.E.emb r) = _
  rw [h, m.rho]
  simp only [map_multiset_sum, Multiset.map_map, Function.comp_def, map_zpow₀, map_mul,
    mul_zpow]
  generalize m.L p = l
  induction l using Multiset.induction with
  | empty => simp
  | cons z l ih => simp [mul_add, ih]

lemma boost_eval (p : Nat.Primes) (j : ℤ) :
    m.σ (m.b p ^ j) = exp (j * (((m.w : ℝ) / 2) * logPrime p)) := by
  rw [map_zpow₀, m.swell_eq, swell, logPrime]
  push_cast
  rw [Complex.exp_int_mul]

namespace Scale.Good

variable {m} {s : m.Scale} {M : ℕ} {ε : ℝ}
  (h : s.Good M ε)
include h

lemma nz (b y) : s.amp b y ≠ 0 := by
  intro e
  have := h.alpha b y
  rw [e, map_zero] at this
  exact (by simp : ((exp (s.lamp b y) : ℝ) : ℂ) ≠ 0) this.symm

lemma tilt (b : Ori) (p : Nat.Primes) (j : ℤ) (x y z : ℝ) {a : A}
    (ha : m.Rent p (sign b * j) a) :
    m.α (s.amp b y * (s.amp b z)⁻¹ * m.lease p (sign b * j) a) *
      s.fac b (shift x p j) z = s.fac b x y * m.σ a := by
  rw [map_mul, map_mul, map_inv₀, h.alpha, h.alpha,
    show m.α (m.lease p (sign b * j) a) = _ from congrArg m.σ ha,
    map_mul, m.boost_eval]
  rw [mul_comm (m.σ a), ← mul_assoc, mul_right_comm _ (m.σ a)]
  congr 1
  simp only [fac, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← exp_add, ← exp_neg]
  unfold shift target slope
  push_cast
  ring_nf

lemma patch (b : Ori) (x y z : ℝ) :
    m.α (s.amp b y * (s.amp b z)⁻¹) * s.fac b x z = s.fac b x y := by
  rw [map_mul, map_inv₀, h.alpha, h.alpha]
  simp only [fac, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← exp_add, ← exp_neg]
  ring_nf

lemma cross {p j r} (e : m.HasTrace p j r) (x y z : ℝ) :
    m.α (s.amp .low y * s.amp .high z * r) =
      (s.fac .low x y : ℂ) * s.fac .high (shift x p j) z * m.s.rho p j := by
  rw [map_mul, map_mul, h.alpha, h.alpha, e.eval, m.boost_eval, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [show (m.n : ℂ) = ((exp (log (m.n : ℝ)) : ℝ) : ℂ) from by
    rw [exp_log (by exact_mod_cast m.pos), Complex.ofReal_natCast]]
  simp only [fac, ← Complex.ofReal_mul, ← exp_add]
  simp only [shift, target, bias, slope, sign]
  push_cast
  ring_nf

lemma paid (b : Ori) {x y} (hm : mesh M x y) :
    m.Stamp M 1 1 (s.amp b y) ∧ m.Stamp M 1 1 (s.amp b y)⁻¹ := by
  refine h.cost b y ?_
  have d : (M : ℝ)⁻¹ ≤ 1 := by
    rcases M.eq_zero_or_pos with e | pos
    · simp [e]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast pos)
  exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp hm.1, abs_le.mp hm.2]))

end Scale.Good

open FRep

variable {m} {p : Nat.Primes}

lemma HasTrace.local_track {k r} (e : m.HasTrace p k r) (hp : p ∈ m.s.good) :
    m.bigR.char (fr p ^ k) = m.τ.val (m.φ r) := by
  rw [← sum_roots, roots_zpow, m.roots hp, m.agree, e]
  simp [Multiset.map_map, map_multiset_sum]

variable {I : Type} [Fintype I] {b : Ori} {M d : ℕ} {t : I → ℤ} {a : I → A}

lemma Echo.local_track (e : m.Echo M p b t a d) (hp : p ∈ m.s.good)
    {x} (hx : x ∈ m.bigR.roots (fr p)) :
    ∑ i, m.τ.val (m.φ (m.lease p (sign b * t i) (a i))) * x ^ (sign b * t i) = 1 := by
  rw [m.roots hp] at hx
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
  calc
    _ = ∑ i, m.j (a i * (z ^ sign b) ^ t i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [m.agree, ← map_zpow₀, ← map_mul, (e.rent i).raw_mul, zpow_mul]
    _ = _ := by rw [← map_sum, e.equation z hz, map_one]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
