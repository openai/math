module

public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Tactic.Linarith

/-!
# Non-strict rank

An explicit (non-typeclass) length valuation on a lattice, in contrast to the canonical
strict valuation `rk` on a ranked lattice. For example subobjects measured at a single
evaluation may have length zero. There is no normalization (we need no endpoints).
The elementary inequalities are as for ranked lattices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Non-strict valuation. -/
structure Subrank (L : Type*) [Lattice L] where
  toFun : L → ℝ
  mono : Monotone toFun
  mod (x y : L) : toFun (x ⊔ y) + toFun (x ⊓ y) = toFun x + toFun y

variable {L : Type*} [Lattice L]

namespace Subrank

instance : CoeFun (Subrank L) (fun _ => L → ℝ) := ⟨toFun⟩

@[ext] theorem ext {f g : Subrank L} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

variable {a b c : L} (r : Subrank L)

def gap (x y : L) : ℝ := r x - r (x ⊓ y)

def dist (x y : L) : ℝ := r.gap x y + r.gap y x

theorem gap_eq (x y : L) : r.gap x y = r (x ⊔ y) - r y := by
  unfold gap
  linarith [r.mod x y]

theorem gap_nonneg (x y : L) : 0 ≤ r.gap x y :=
  sub_nonneg.mpr (r.mono inf_le_left)

theorem gap_of_le (h : a ≤ b) : r.gap a b = 0 := by
  rw [gap, inf_eq_left.mpr h, sub_self]

theorem gap_of_ge (h : b ≤ a) : r.gap a b = r a - r b := by
  rw [gap, inf_eq_right.mpr h]

@[simp] theorem gap_self (x : L) : r.gap x x = 0 := r.gap_of_le le_rfl

theorem gap_mono {x x' y y' : L} (hx : x ≤ x') (hy : y' ≤ y) : r.gap x y ≤ r.gap x' y' :=
  calc
    _ ≤ r.gap x y' := sub_le_sub le_rfl (r.mono (inf_le_inf le_rfl hy))
    _ ≤ _ := by rw [gap_eq, gap_eq]; exact sub_le_sub (r.mono (sup_le_sup hx le_rfl)) le_rfl

theorem gap_triangle (x y z : L) : r.gap x z ≤ r.gap x y + r.gap y z := by
  calc
    _ ≤ r.gap x y + r.gap (x ⊓ y) z := by
      have h : r (x ⊓ y ⊓ z) ≤ r (x ⊓ z) := r.mono (inf_le_inf inf_le_left le_rfl)
      unfold gap
      linarith
    _ ≤ _ := add_le_add le_rfl (r.gap_mono inf_le_right le_rfl)

theorem gap_sup_inf (a b c d : L) :
    r.gap (a ⊔ c) (b ⊔ d) + r.gap (a ⊓ c) (b ⊓ d) ≤ r.gap a b + r.gap c d := by
  have h : r ((a ⊓ b) ⊔ (c ⊓ d)) ≤ r ((a ⊔ c) ⊓ (b ⊔ d)) :=
    r.mono (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
  unfold gap
  rw [inf_inf_inf_comm]
  linarith [r.mod a c, r.mod (a ⊓ b) (c ⊓ d)]

theorem sub_le_gap (x y : L) : r x - r y ≤ r.gap x y :=
  sub_le_sub le_rfl (r.mono inf_le_right)

theorem sub_eq_gap_sub (x y : L) : r x - r y = r.gap x y - r.gap y x := by
  rw [gap, gap, inf_comm]
  linarith

theorem gap_le_dist (x y : L) : r.gap x y ≤ r.dist x y :=
  le_add_of_nonneg_right (r.gap_nonneg y x)

theorem dist_eq (x y : L) : r.dist x y = r (x ⊔ y) - r (x ⊓ y) := by
  rw [dist, gap, gap_eq, sup_comm]
  linarith

theorem dist_comm (x y : L) : r.dist x y = r.dist y x := add_comm _ _

theorem dist_nonneg (x y : L) : 0 ≤ r.dist x y :=
  (r.gap_nonneg x y).trans (r.gap_le_dist _ _)

theorem dist_of_le (h : a ≤ b) : r.dist a b = r b - r a := by
  rw [dist, r.gap_of_le h, r.gap_of_ge h, zero_add]

@[simp] theorem dist_self (x : L) : r.dist x x = 0 := by
  rw [dist, gap_self, add_zero]

theorem dist_triangle (x y z : L) : r.dist x z ≤ r.dist x y + r.dist y z := by
  unfold dist
  linarith [r.gap_triangle x y z, r.gap_triangle z y x]

theorem dist_sup_inf (a b c d : L) :
    r.dist (a ⊔ c) (b ⊔ d) + r.dist (a ⊓ c) (b ⊓ d) ≤ r.dist a b + r.dist c d := by
  unfold dist
  linarith [r.gap_sup_inf a b c d, r.gap_sup_inf b a d c]

variable {M : Type*} [Lattice M]

theorem gap_map_le (s : Subrank M) (f : L → M) (hf : Monotone f)
    (t : ℝ) (h : ∀ x y, x ≤ y → s (f y) - s (f x) ≤ t * (r y - r x)) (a b : L) :
    s.gap (f a) (f b) ≤ t * r.gap a b :=
  le_trans
    (sub_le_sub le_rfl (s.mono (le_inf (hf inf_le_left) (hf inf_le_right))))
    (h (a ⊓ b) a inf_le_left)

end Subrank

namespace Ranked

variable [Ranked L]

/-- Canonical valuation. -/
def subrank (L : Type*) [Lattice L] [Ranked L] : Subrank L :=
  ⟨rk, rk_mono, rk_sup_add_rk_inf⟩

@[simp] theorem subrank_apply (x : L) : subrank L x = rk x := rfl
@[simp] theorem subrank_gap (x y : L) : (subrank L).gap x y = gap x y := rfl
@[simp] theorem subrank_dist (x y : L) : (subrank L).dist x y = rdist x y := rfl

end Ranked
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Subrank

variable {L : Type*} [Lattice L] (r : Subrank L) {a b c d : L}

theorem eq_of_zero (h : r.dist a b = 0) : r a = r b := by
  rw [← sub_eq_zero, sub_eq_gap_sub]
  unfold dist at h
  linarith [r.gap_nonneg a b, r.gap_nonneg b a]

theorem dist_congr (h : r.dist a c = 0) (k : r.dist b d = 0) :
    r.dist a b = r.dist c d := by
  linarith [r.dist_triangle a c b, r.dist_triangle c d b, r.dist_triangle c a d,
    r.dist_triangle a b d, r.dist_comm b d, r.dist_comm a c]

theorem dist_sup_right (a b c : L) : r.dist (a ⊔ c) (b ⊔ c) ≤ r.dist a b :=
  (le_add_of_nonneg_right (r.dist_nonneg ..)).trans
    ((r.dist_sup_inf ..).trans_eq (by rw [dist_self, add_zero]))

theorem dist_inf_right (a b c : L) : r.dist (a ⊓ c) (b ⊓ c) ≤ r.dist a b :=
  (le_add_of_nonneg_left (r.dist_nonneg ..)).trans
    ((r.dist_sup_inf ..).trans_eq (by rw [dist_self, add_zero]))

end OAI.NumberTheory.Langlands.Subrank
