module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic

/-!
# Doubling a ring of roots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections.Toric (DyadRoot)

/-- Torsion ring of order 2^n. -/
abbrev Loop (n : ℕ) : Type := DyadRoot.grid n

namespace Loop
variable {m n : ℕ}

def inc (h : m ≤ n) : Loop m →* Loop n :=
  Subgroup.inclusion (DyadRoot.grid_mono h)
lemma inc_inj (h : m ≤ n) : Function.Injective (inc h) := Subgroup.inclusion_injective _
lemma card (n) : Nat.card (Loop n) = 2^n := DyadRoot.card_grid _

def up : Loop n →* Loop (n+1) := inc n.le_succ

def bit (z : Loop (n+1)) (p : Bool × Loop n) : Loop (n+1) :=
  up p.2 * if p.1 then z else 1

def flip (y : Loop n) : Equiv.Perm (Bool × Loop n) where
  toFun p := (p.1, p.2 * if p.1 then y else 1)
  invFun p := (p.1, p.2 * (if p.1 then y else 1)⁻¹)
  left_inv p := by cases p with | mk b _ => cases b <;> simp
  right_inv p := by cases p with | mk b _ => cases b <;> simp

lemma flip_bit (y : Loop n) (p) :
    up (flip y p).2 = bit (up y) p := by
  cases p with | mk b u => cases b <;> simp [flip, bit]

lemma bit_shift (z : Loop (n+1)) (p : Bool × Loop n) (g) :
    bit z (p.1,p.2*g) = bit z p * up g := by
  simp only [bit,map_mul]
  exact mul_right_comm ..

lemma flip_shift (y : Loop n) (p : Bool × Loop n) (g) :
    flip y (p.1,p.2*g) = ((flip y p).1,(flip y p).2*g) := by
  exact Prod.ext rfl (mul_right_comm _ _ _)

lemma outside (n) : ∃ z : Loop (n+1), z ∉ Set.range up := by
  by_contra! h
  have l := Nat.card_le_card_of_surjective up h
  rw [card,card,pow_succ] at l
  have : 0 < 2^n := by positivity
  omega

lemma outside_shift {z : Loop (n+1)} (hz : z ∉ Set.range up) (y : Loop n) :
    z * up y ∉ Set.range up := by
  rintro ⟨u,h⟩
  exact hz ⟨u/y, by rw [map_div,h,mul_div_cancel_right]⟩

lemma bit_bijective {z : Loop (n+1)} (hz : z ∉ Set.range up) :
    Function.Bijective (bit z) := by
  have ne (x y : Loop n) : up x ≠ up y * z :=
    fun e => outside_shift hz y ⟨x,e.trans (mul_comm ..)⟩
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨_|_,x⟩ ⟨_|_,y⟩ <;> simp [bit]
    · exact fun h => inc_inj _ h
    · exact ne x y
    · exact (ne _ _).symm
    · exact fun h => inc_inj _ h
  · simp [Nat.card_prod,pow_succ']
end Loop
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
