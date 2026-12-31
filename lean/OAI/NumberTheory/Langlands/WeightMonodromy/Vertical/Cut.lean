module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Survey
public import OAI.NumberTheory.Langlands.Split.Opposed
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid.Restrict
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Vertical strips

Introduce spare depths e disjoint from d. Running d forward and e backward
gives exact opposed filtrations, splitting the box into layers. Projecting to a
layer amounts exactly to shrinking to the floor which used d through the
beginning of the layer and e through the reverse beginning.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Restr Finset
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {V A G : Type} [Fintype V] [Fintype A]
  {D : Diagram C V A G} {W : World V A G} {ι : Type} [Fintype ι]

/-- Choices for cutting into layers. -/
structure Cut (s : Desk D W) where
  e : V → ℝ
  n : ℕ
  pos : 0 < n
  nonneg : 0 ≤ e
  dot : W.dot e = W.degree s.a
  spare {v} : 0 < s.d v → e v = 0

namespace Cut

variable {s : Desk D W} (c : Cut s)

/-- Thickness of a layer. -/
def step : ℝ := (c.n : ℝ)⁻¹

theorem step_pos : 0 < c.step := inv_pos.mpr (Nat.cast_pos.mpr c.pos)

theorem mul_step : c.n * c.step = 1 :=
  mul_inv_cancel₀ (Nat.cast_pos.mpr c.pos : (0 : ℝ) < c.n).ne'

/-- Height of the i-th cut. -/
def t (i : ℕ) : ℝ := min i c.n * c.step

@[simp] theorem t_zero : c.t 0 = 0 := by simp [t]
@[simp] theorem t_last : c.t c.n = 1 := by simp [t, c.mul_step]

theorem t_succ (i : Fin c.n) : c.t (i.val + 1) = c.t i + c.step := by
  unfold t
  rw [min_eq_left, min_eq_left, Nat.cast_add, Nat.cast_one, add_mul, one_mul] <;> exact_mod_cast (by omega)

theorem t_nonneg (i : ℕ) : 0 ≤ c.t i :=
  mul_nonneg (by positivity) c.step_pos.le

theorem t_le (i : ℕ) : c.t i ≤ 1 := by
  rw [← c.mul_step]
  apply mul_le_mul_of_nonneg_right _ c.step_pos.le
  exact_mod_cast min_le_right i c.n

theorem t_mono : Monotone c.t := by
  intro i j h
  unfold t
  have := c.step_pos
  gcongr

/-- Main depths. -/
def mainD (i : ℕ) : V → ℝ := c.t i • s.d

/-- Spare depths. -/
def back (i : ℕ) : V → ℝ := (1 - c.t i) • c.e

theorem mainD_nonneg (i) : 0 ≤ c.mainD i := fun v =>
  mul_nonneg (c.t_nonneg i) (s.nonneg v)

theorem mainD_le (i) : c.mainD i ≤ s.d := fun v =>
  mul_le_of_le_one_left (s.nonneg v) (c.t_le i)

theorem back_nonneg (i) : 0 ≤ c.back i := fun v =>
  mul_nonneg (sub_nonneg.mpr (c.t_le i)) (c.nonneg v)

/-- Floor combining arbitrary main and backward cuts. -/
def floor (i j : ℕ) : V → ℝ := s.a + c.mainD i + c.back j

theorem le_floor (i j) : s.a ≤ c.floor i j :=
  (le_add_of_nonneg_right (c.mainD_nonneg i)).trans
    (le_add_of_nonneg_right (c.back_nonneg j))

theorem degree_floor (i j) :
    W.degree (c.floor i j) = (c.t j - c.t i) * W.degree s.a := by
  rw [floor, degree_add, degree_add, mainD, dot_smul, s.dot, back, dot_smul, c.dot]
  ring

theorem floor_apply (i j) {v} (hv : 0 < s.d v) :
    c.floor i j v = (s.a + c.mainD i) v := by
  simp [floor, back, c.spare hv]

private theorem ker_mono {a b : V → ℝ} (ha : s.a ≤ a) (h : a ≤ b) :
    (D.shrink s.x s.a s.x a).ker ≤ (D.shrink s.x s.a s.x b).ker := by
  rw [s.valid.floor_kernel s.width ha, s.valid.floor_kernel s.width (ha.trans h)]
  exact sup_mono_fun fun v _ => s.valid.read_range_mono v s.width le_rfl (h v) le_rfl

def lo (i : ℕ) : Sb s.X := (D.shrink s.x s.a s.x (s.a + c.mainD i)).ker

def hi (i : ℕ) : Sb s.X := (D.shrink s.x s.a s.x (s.a + c.back i)).ker

theorem lo_mono : Monotone c.lo :=
  fun _ _ h => ker_mono (le_add_of_nonneg_right (c.mainD_nonneg _))
    (add_le_add le_rfl (fun v => mul_le_mul_of_nonneg_right (c.t_mono h) (s.nonneg v)))

theorem hi_anti : Antitone c.hi :=
  fun _ _ h => ker_mono (le_add_of_nonneg_right (c.back_nonneg _))
    (add_le_add le_rfl (fun v =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left (c.t_mono h) _) (c.nonneg v)))

private theorem len_ker {b : V → ℝ} (hb : s.a ≤ b) {t : ℝ} (ht : t ≤ 1)
    (he : W.degree b = (1 - t) * W.degree s.a) :
    (len C).sb (D.shrink s.x s.a s.x b).ker = t * len C s.X := by
  have h := mul_nonneg (sub_nonneg.mpr ht) s.degree
  rw [s.valid.len_floor_kernel s.width hb s.degree (he ▸ h), Desk.X,
    s.valid.len_box s.width, max_eq_left s.degree, he]
  ring

theorem lo_len (i) : (len C).sb (c.lo i) = c.t i * len C s.X := by
  apply len_ker (le_add_of_nonneg_right (c.mainD_nonneg i)) (c.t_le i)
  rw [degree_add, mainD, dot_smul, s.dot, sub_mul, one_mul]

theorem hi_len (i) : (len C).sb (c.hi i) = (1 - c.t i) * len C s.X := by
  apply len_ker (le_add_of_nonneg_right (c.back_nonneg i)) (sub_le_self _ (c.t_nonneg i))
  rw [degree_add, back, dot_smul, c.dot, sub_mul 1 (1 - c.t i), one_mul]

theorem lo_sup_hi (i j) :
    c.lo i ⊔ c.hi j = (D.shrink s.x s.a s.x (c.floor i j)).ker := by
  unfold lo hi
  have hm : s.a ≤ s.a + c.mainD i := le_add_of_nonneg_right (c.mainD_nonneg i)
  have hb : s.a ≤ s.a + c.back j := le_add_of_nonneg_right (c.back_nonneg j)
  apply le_antisymm
  · exact sup_le (ker_mono hm (le_add_of_nonneg_right (c.back_nonneg j)))
      (ker_mono hb (add_le_add hm le_rfl))
  rw [s.valid.floor_kernel s.width hm, s.valid.floor_kernel s.width hb,
    s.valid.floor_kernel s.width (c.le_floor i j)]
  apply Finset.sup_le
  intro v hv
  rcases (show 0 ≤ s.d v from s.nonneg v).lt_or_eq with h|h
  · rw [c.floor_apply i j h]
    exact le_sup_of_le_left (le_sup_of_le hv le_rfl)
  · have hf : c.floor i j v = (s.a + c.back j) v := by simp [floor, mainD, ← h]
    rw [hf]
    exact le_sup_of_le_right (le_sup_of_le hv le_rfl)

theorem compl (i) : IsCompl (c.lo i) (c.hi i) := by
  have htop : c.lo i ⊔ c.hi i = ⊤ := by
    apply (len_faithful C).sb_eq le_top
    rw [Length.sb_top, c.lo_sup_hi, len_ker (c.le_floor i i) (le_refl 1), one_mul]
    rw [c.degree_floor, sub_self, sub_self]
  refine ⟨?_, codisjoint_iff.mpr htop⟩
  rw [disjoint_iff, ← (len_faithful C).sb_eq_zero]
  have h := (len C).modular (c.lo i) (c.hi i)
  rw [htop, Length.sb_top, lo_len, hi_len] at h
  linarith

/-- Opposed vertical flags. -/
def opposed : Split.Opposed s.X c.n where
  lo := c.lo
  hi := c.hi
  mono := c.lo_mono
  anti := c.hi_anti
  compl := c.compl
  first := by
    apply (len_faithful C).sb_eq le_top
    simp [hi_len]
  last := by
    apply (len_faithful C).sb_eq le_top
    simp [lo_len]

/-- Layer split. -/
def split : Split s.X (Fin c.n) := c.opposed.split

theorem part_Iic (i : Fin c.n) : c.split.part (Set.Iic i) = c.lo (i.val + 1) := by
  convert! c.opposed.part_lo (i.val + 1)
  ext j
  exact Nat.lt_succ_iff.symm

theorem stable (P : Survey s ι) (i : Fin c.n) :
    P.split.Stable (c.split.part (Set.Iic i)) := by
  rw [c.part_Iic]
  exact P.stable (c.mainD_nonneg _) (c.mainD_le _)

/-- Mixed floor leaving just one layer to read. -/
def mixed (i : Fin c.n) := c.floor i (i.val + 1)

theorem le_mixed (i : Fin c.n) : s.a ≤ c.mixed i := c.le_floor _ _

theorem degree_mixed (i : Fin c.n) :
    W.degree (c.mixed i) = c.step * W.degree s.a := by
  rw [mixed, degree_floor, t_succ, add_sub_cancel_left]

/-- Projection duplicates shrinking. -/
theorem ker_proj (i : Fin c.n) :
    (c.split.proj {i}).ker = (D.shrink s.x s.a s.x (c.mixed i)).ker :=
  (c.opposed.ker_proj_layer i).trans (c.lo_sup_hi ..)

end Cut

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
