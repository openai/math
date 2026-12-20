module

public import OAI.NumberTheory.RankCircuits.Square.Stamp

/-!
# Slot menu

Frequency/thickness labels in a filtered square (FS). We reuse
`OAI.NumberTheory.RankCircuits.Square.Stamp`; in particular we permit arbitrary real
thickness and reuse the bound `b ≤ 2*a`. Our squares always offer a
canonical countable family of slots of unbounded length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.RankCircuits.Square.Stamp

variable (s : Stamp)

/-- Critical width (FS μ; *not* Band.mu). -/
def width : ℝ := s.t * s.ell

/-- Power rate per unit thickness, multiplied by the thickness. -/
def nu : ℝ := s.t * (s.a⁻¹ - s.b⁻¹)

/-- Average inverse frequency. -/
def rate : ℝ := s.nu / s.width

theorem width_pos : 0 < s.width := mul_pos s.t_pos s.ell_pos
theorem nu_pos : 0 < s.nu := mul_pos s.t_pos s.mu_pos
theorem rate_pos : 0 < s.rate := div_pos s.nu_pos s.width_pos

theorem rate_mul : s.rate * s.width = s.nu := div_mul_cancel₀ _ s.width_pos.ne'

theorem rate_eq : s.rate = s.mu / s.ell :=
  mul_div_mul_left _ _ s.t_pos.ne'

theorem inv_b_le_rate : s.b⁻¹ ≤ s.rate := by
  rw [s.rate_eq, le_div_iff₀ s.ell_pos]
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos))
    (inv_pos.mpr s.pos').le).trans_eq
  unfold Band.mu
  field_simp [s.pos.ne', s.pos'.ne']

theorem rate_le_inv_a : s.rate ≤ s.a⁻¹ := by
  rw [s.rate_eq, div_le_iff₀ s.ell_pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos s.pos' s.pos)) (inv_pos.mpr s.pos).le)
  apply le_of_eq
  unfold Band.mu
  field_simp [s.pos.ne', s.pos'.ne']

/-- Restrict thickness keeping the band fixed. -/
def Thin (v : Stamp) : Prop := s.toBand = v.toBand ∧ s.t ≤ v.t

@[refl] theorem Thin.refl : s.Thin s := ⟨rfl, le_rfl⟩

variable {s v r : Stamp}

@[trans] theorem Thin.trans (h : s.Thin v) (k : v.Thin r) : s.Thin r :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem Thin.width_le (h : s.Thin v) : s.width ≤ v.width := by
  rw [width,width,h.1]
  exact mul_le_mul_of_nonneg_right h.2 v.ell_pos.le

theorem Thin.rate (h : s.Thin v) : s.rate = v.rate := by
  rw [rate_eq,rate_eq,h.1]

/-- Reserved slots, used e.g. to define the register. -/
def long (n : ℕ) : Stamp :=
  { a := 1
    b := Real.exp (1/4)
    pos := one_pos
    lt := Real.one_lt_exp_iff.mpr (by norm_num)
    t := 4 * (n+1)
    t_pos := by positivity
    b_le := by
      rw [mul_one, ← Real.le_log_iff_exp_le (by norm_num)]
      exact le_trans (by norm_num : (1:ℝ)/4 ≤ 1-2⁻¹) (Real.one_sub_inv_le_log_of_pos (by norm_num)) }

theorem long_ell (n : ℕ) : (long n).ell = 1/4 := by
  simp [Band.ell, long]

@[simp] theorem long_width (n : ℕ) : (long n).width = n+1 := by
  rw [width, long_ell]
  simp only [long]
  ring

end OAI.NumberTheory.RankCircuits.Square.Stamp

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits.Square (Stamp)

/-- Menu of slots. -/
structure Menu where
  carrier : Set Stamp
  reserved (n : ℕ) : Stamp.long n ∈ carrier

namespace Menu

instance : SetLike Menu Stamp where
  coe := Menu.carrier
  coe_injective := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

@[simp] theorem long_mem (M : Menu) (n : ℕ) : Stamp.long n ∈ M := M.reserved n

instance : PartialOrder Menu := .ofSetLike Menu Stamp

instance : OrderTop Menu where
  top := ⟨Set.univ, fun _ => trivial⟩
  le_top _ _ _ := trivial

@[simp] theorem mem_top (s : Stamp) : s ∈ (⊤ : Menu) := trivial

def generated (S : Set Stamp) : Menu :=
  ⟨S ∪ Set.range Stamp.long, fun n => Or.inr ⟨n,rfl⟩⟩

theorem subset_generated (S : Set Stamp) : S ⊆ generated S := fun _ h => Or.inl h

theorem countable_generated {S : Set Stamp} (h : S.Countable) :
    (generated S : Set Stamp).Countable :=
  h.union (Set.countable_range Stamp.long)

end Menu
end OAI.NumberTheory.ShaFiniteness
