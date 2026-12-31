module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Clock
public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Geometry up to negligible errors

The quantities `gap`, `gap2`, `dot` are respectively distance, squared
distance, and cone pairing in ink. In particular on the moderate part
(`Tame`) one can calculate as if in a cone. We use raw trajectories,
not necessarily tame, and have unconditional comparison inequalities
(e.g. `gap_triangle`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse

variable [Scope] [Clock] {X : ∀ [Tick], Type*}
  [∀ [Tick], MetricSpace X]
variable (x y z w : ∀ [Tick], X)

/-- Distance up to negligible error. -/
def gap : HR := ink (dist x y)

/-- Squared distance up to negligible error. -/
def gap2 : HR := ink (dist x y ^ 2)

/-- Negligible distance. -/
def Hazy : Prop := gap x y = 0

lemma gap_comm : gap x y = gap y x := by
  apply ink_congr; pulse; exact dist_comm ..

lemma gap_nonneg : 0 ≤ gap x y := by
  apply ink_nonneg; pulse; exact dist_nonneg

lemma gap_triangle : gap x z ≤ gap x y + gap y z := by
  rw [gap, gap, gap, ← ink_add]; apply ink_le; pulse; exact dist_triangle ..

lemma gap_self : gap x x = 0 := by
  rw [gap, ← ink_zero]; apply ink_congr; pulse; exact dist_self _

lemma gap_triangle4 : gap x w ≤ gap x y + gap y z + gap z w :=
  (gap_triangle x z w).trans (by gcongr; exact gap_triangle x y z)

lemma gap2_nonneg : 0 ≤ gap2 x y := by
  apply ink_nonneg; pulse; exact sq_nonneg _

lemma gap2_comm : gap2 x y = gap2 y x := by
  apply ink_congr; pulse; rw [dist_comm]

lemma moderate_of_moderate_sq {a : HR} (h : Moderate base (a^2)) : Moderate base a :=
  (moderate_one.add h).of_abs_le <| by
    apply le_trans _ (le_abs_self _); rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (1-a),sq_nonneg (1+a)]

lemma moderate_gap : Moderate base (gap x y) ↔ Moderate base (gap2 x y) := by
  rw [gap,gap2, moderate_ink, moderate_ink, show glim (dist x y ^ 2) = glim (dist x y)^2 by pulse; rfl]
  exact ⟨(·.pow _), moderate_of_moderate_sq⟩

lemma gap_sq (h : Moderate base (gap x y)) :
    gap x y ^ 2 = gap2 x y := (ink_pow (moderate_ink.mp h) _).symm

section

variable {x y z}

lemma hazy_gap2 : Hazy x y ↔ gap2 x y = 0 := by
  constructor
  · intro (h : gap x y = 0)
    rw [← gap_sq x y (h ▸ moderate_zero), h]; simp
  · intro h
    apply sq_eq_zero_iff.mp
    rwa [gap_sq x y ((moderate_gap x y).mpr (h ▸ moderate_zero))]

lemma hazy_iff : Hazy x y ↔ Negligible base (glim (dist x y)) := ink_eq_zero

lemma hazy_of_eq (h : Often (x = y)) : Hazy x y := by
  rw [Hazy, gap, ← ink_zero]; apply ink_congr; pulse [h] with h; rw [h,dist_self]

lemma Hazy.refl (x : ∀ [Tick], X) : Hazy x x := gap_self x

lemma Hazy.symm (h : Hazy x y) : Hazy y x := (gap_comm y x).trans h

lemma Hazy.trans (h : Hazy x y) (g : Hazy y z) : Hazy x z := by
  rw [Hazy] at *
  exact ((gap_triangle x y z).trans_eq (by rw [h,g,add_zero])).antisymm (gap_nonneg x z)

lemma Hazy.gsubst (h : Hazy x y) (z : ∀ [Tick], X) : gap x z = gap y z := by
  rw [Hazy] at h
  linarith only [gap_triangle x y z, gap_triangle y x z, gap_comm x y, h]

end

variable [∀ [Tick], Zero X]

/-- Cone pairing up to negligible error. -/
def dot : HR := ink (pairing x y)

/-- Norm moderate. -/
def Tame : Prop := Moderate base (gap x 0)

lemma dot_comm : dot x y = dot y x := by
  apply ink_congr; pulse; rw [pairing_comm]

lemma dot_self : dot x x = gap2 x 0 := by
  apply ink_congr; pulse; rw [pairing_self]

lemma power_nn : 0 ≤ dot x x := dot_self x ▸ gap2_nonneg x 0

lemma dot_zero : dot x 0 = 0 := by
  rw [← ink_zero]; apply ink_congr; pulse; exact pairing_zero _

lemma gap2_eq : gap2 x y = dot x x + dot y y - 2*dot x y := by
  rw [dot,dot,dot, ← ink_add, ← ink_two_mul, ← ink_sub]
  apply ink_congr; pulse; rw [dist_sq_eq,pairing_self,pairing_self]

section
variable {x y}

lemma tame_dot : Tame x ↔ Moderate base (dot x x) := by
  rw [dot_self]; exact moderate_gap x 0

lemma tame_iff : Tame x ↔ Moderate base (glim (dist x 0)) := moderate_ink

lemma Tame.self (h : Tame x) : Moderate base (gap x 0) := h

lemma Tame.near (hy : Tame y) (h : Moderate base (gap x y)) : Tame x :=
  (h.add hy.self).of_le (gap_nonneg x 0) (gap_triangle x y 0)

lemma Tame.mgap (hx : Tame x) (hy : Tame y) : Moderate base (gap x y) :=
  (hx.self.add (gap_comm y 0 ▸ hy.self)).of_le (gap_nonneg x y) (gap_triangle x 0 y)

lemma Tame.gsq (hx : Tame x) (hy : Tame y) : gap x y ^ 2 = gap2 x y :=
  gap_sq x y (hx.mgap hy)

lemma Tame.power (hx : Tame x) : gap x 0 ^ 2 = dot x x :=
  (gap_sq x 0 hx.self).trans (dot_self x).symm

end

variable [∀ [Tick], CAT0Cone X]

lemma dot_quad (h₁ : Moderate base (gap x y)) (h₂ : Moderate base (gap z w)) :
    |dot x z - dot x w - dot y z + dot y w| ≤ gap x y * gap z w := by
  rw [dot,dot,dot,dot, ← ink_sub, ← ink_sub, ← ink_add, ← ink_abs,
    gap,gap, ← ink_mul (moderate_ink.mp h₁) (moderate_ink.mp h₂)]
  apply ink_le; pulse; exact pairing_quadrilateral ..

section
variable {x y z}

lemma dot_lip (h : Moderate base (gap x y)) (hz : Tame z) :
    |dot x z - dot y z| ≤ gap x y * gap z 0 := by
  simpa only [dot_zero, sub_zero, add_zero] using dot_quad x y z 0 h hz

lemma Hazy.gsubst_dot (h : Hazy x y) (hz : Tame z) : dot x z = dot y z := by
  rw [Hazy] at h
  simpa [h,sub_eq_zero] using dot_lip (x:=x) (y:=y) (h ▸ moderate_zero) hz

lemma dot_abs (hx : Tame x) (hy : Tame y) :
    |dot x y| ≤ gap x 0 * gap y 0 := by
  simpa only [dot_comm 0 y,dot_zero,sub_zero] using dot_lip hx.self hy

lemma Tame.mdot (hx : Tame x) (hy : Tame y) : Moderate base (dot x y) :=
  (hx.self.mul hy.self).of_abs_le ((dot_abs hx hy).trans (le_abs_self _))

end

/-- Addition given by CAT cone addition. -/
class SectorPlus (Y : Type*) [MetricSpace Y] [Zero Y] [Add Y] : Prop where
  plus (a b : Y) : a + b = coneAdd a b

variable [∀ [Tick], Add X] [∀ [Tick], SectorPlus X]

lemma dot_super : dot x z + dot y z ≤ dot (x+y) z := by
  rw [dot,dot, ← ink_add]; apply ink_le; pulse
  rw [SectorPlus.plus x]
  exact pairing_coneAdd_ge ..

lemma dot_plus : dot (x+y) (x+y) = dot x x + dot y y + 2*dot x y := by
  unfold dot
  rw [← ink_add, ← ink_two_mul, ← ink_add]
  apply ink_congr; pulse
  rw [SectorPlus.plus, pairing_coneAdd_self]

lemma dot_plus_left : dot (x+y) x = dot x x + dot y x := by
  unfold dot; rw [← ink_add]; apply ink_congr; pulse
  rw [SectorPlus.plus, pairing_coneAdd_left, pairing_comm x y]

lemma dot_plus_right : dot (x+y) y = dot x y + dot y y := by
  unfold dot; rw [← ink_add]; apply ink_congr; pulse
  rw [SectorPlus.plus, pairing_coneAdd_right]

lemma gap_plus : gap (x+y) (z+w) ≤ gap x z + gap y w := by
  unfold gap; rw [← ink_add]; apply ink_le; pulse
  rw [SectorPlus.plus, SectorPlus.plus z]
  exact dist_coneAdd_le ..

lemma gap_tr : gap (x+z) (y+z) ≤ gap x y :=
  (gap_plus x z y z).trans_eq (by rw [gap_self z, add_zero])

lemma gap2_tr : gap2 (x+z) (y+z) ≤ gap2 x y := by
  apply ink_le; pulse
  apply pow_le_pow_left₀ dist_nonneg
  rw [SectorPlus.plus, SectorPlus.plus y]
  exact (dist_coneAdd_le ..).trans_eq (by rw [dist_self, add_zero])

variable {x y z w}

lemma Hazy.plus (h : Hazy x z) (g : Hazy y w) : Hazy (x+y) (z+w) := by
  rw [Hazy] at *
  exact le_antisymm ((gap_plus x y z w).trans_eq (by rw [h,g,add_zero])) (gap_nonneg _ _)

lemma Tame.plus (hx : Tame x) (hy : Tame y) : Tame (x+y) := by
  rw [tame_dot,dot_plus,two_mul]
  exact ((hx.mdot hx).add (hy.mdot hy)).add ((hx.mdot hy).add (hx.mdot hy))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
