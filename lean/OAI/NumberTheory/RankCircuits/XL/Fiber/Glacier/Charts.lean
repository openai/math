module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Branches
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology

/-!
# Local reads

`F` is the read of a vector and all its local translates.
The relations here express right invariance from properties of
the vector and left constraints from symmetries of the read.
-/

variable {q : Primes} {A : Type*}

def AtFlag (n : ℕ) (F : Gq q → A) : Prop :=
  ∀ (g) (k : Kq q), k ∈ flag q n → F (g * kin q k) = F g

def Balanced (F : Gq q → A) : Prop :=
  ∀ (z : ℤ_[q]ˣ) (g), F (kin q (diagA z) * g) = F g

/-- For reads of residue type. -/
def NFixed (F : Gq q → A) : Prop :=
  ∀ x g, F (upper x * g) = F g

variable {n : ℕ} {F : Gq q → A}

lemma AtFlag.base (h : AtFlag n F) {k} (hk : k ∈ flag q n) :
    F (kin q k) = F 1 := by simpa using h 1 k hk

lemma AtFlag.lines (h : AtFlag n F) {k k' : Kq q}
    (e : Agree (kin q k) (kin q k')) :
    F (kin q k') = F (kin q k) := by
  simpa using h (kin q k) _ (agree_flag e n)

lemma AtFlag.chart (h : AtFlag n F) (k : Kq q) :
    ∃ t : ℤ_[q], F (kin q k) = F (kin q (lower t)) ∨
      F (kin q k) = F (turn * kin q (lower t)) := by
  obtain ⟨k', e, t, r⟩ := kin_chart (kin q k)
  refine ⟨t, ?_⟩
  rw [h.lines e]
  rcases r with rfl|rfl
  · exact Or.inl rfl
  · right
    rw [map_mul, kin_turn]

lemma AtFlag.low (h : AtFlag n F) (t : ℤ_[q]) (ht : (q.val : ℤ_[q]) ^ n ∣ t) :
    F (kin q (lower t)) = F 1 :=
  h.base (by rwa [mem_flag, lower_c, residue_eq_zero_iff])

lemma Balanced.unit (h : Balanced F) (hf : AtFlag n F) (t : ℤ_[q]) (z : ℤ_[q]ˣ) :
    F (kin q (lower (t * z))) = F (kin q (lower t)) := by
  have c : diagA z * lower (t * z) = lower t * diagA z := by ext <;> simp
  rw [← h z, ← map_mul, c, map_mul]
  exact hf _ _ (diagA_mem_flag ..)

lemma NFixed.w (h : NFixed F) (x : ℚ_[q]) :
    F (turn * lower x) = F turn := by
  have c : turn * lower x = upper (-x) * turn := by ext <;> simp
  rw [c]
  exact h _ _

lemma NFixed.base (h : NFixed F) (x : ℚ_[q]) : F (upper x) = F 1 := by simpa using h x 1

/-- Iwahori, residue type: two possible reads on K. -/
lemma NFixed.iw (h : NFixed F) (hf : AtFlag 1 F) (k : Kq q) :
    F (kin q k) = F 1 ∨ F (kin q k) = F turn := by
  by_cases hu : IsUnit k.c
  · right
    obtain ⟨t, ht⟩ := hu.exists_right_inv
    let k' := upper (-(k.a * t)) * k
    have e : Agree (kin q turn) (kin q k') := by
      rw [agree_kin]
      have z : k'.a = 0 := by dsimp [k']; simp; linear_combination -k.a * ht
      rw [mul_c, z, inv_d, turn_a]
      simp
    simpa only [k', map_mul, kin_upper, h _ _, kin_turn] using hf.lines e
  · left
    exact hf.base (by rw [mem_flag, residue_eq_zero_iff, pow_one]; exact (padic_not_isUnit ..).mp hu)

variable [AddCommGroup A]

/-- Manin-style relations, from graph reads. -/
structure Arc (F : Gq q → A) : Prop where
  skew (g) : F (turn * g) = - F g
  split (x y : ℚ_[q]) (h : x * y = 1) (g) :
    F (upper x * g) + F (lower y * g) = F g

lemma Arc.base (h : Arc F) {x y} (e : x * y = 1) :
    F (upper x) + F (lower y) = F 1 := by simpa using h.split _ _ e 1

/-- Iwahori, graph type: detection. -/
lemma Arc.iw (h : Arc F) (hf : AtFlag 1 F) (e : F 1 = 0) (k : Kq q) :
    F (kin q k) = 0 := by
  obtain ⟨t, ht⟩ := hf.chart k
  have low : F (kin q (lower t)) = 0 := by
    by_cases hu : IsUnit t
    · obtain ⟨s, hs⟩ := hu.exists_left_inv
      have he : (s : ℚ_[q]) * t = 1 := by rw [← PadicInt.coe_mul, hs]; simp
      have eq := h.base he
      rw [← kin_upper, hf.base (upper_mem_flag ..), ← kin_lower] at eq
      exact add_eq_left.mp eq
    · rw [hf.low, e]
      rwa [pow_one, ← padic_not_isUnit]
  rcases ht with ht|ht
  · exact ht.trans low
  · rw [ht, h.skew, low, neg_zero]
