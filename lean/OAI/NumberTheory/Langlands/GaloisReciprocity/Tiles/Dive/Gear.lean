module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Stake
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Preparing for deep synthesis

At horizon √g the negative pad can be encoded by its digits
as-is. Work at radix with logarithm about 2g.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive

open Analysis.Langlands
open Logic.Langlands.Pulse Real ArithmeticGeometry.Langlands.Pack

def drum (a : Pad ℝ) := 5 ^ ⌈2*a.g / log 5⌉₊

structure Gear (K : ℕ) (a : Pad ℝ) (n : ℕ) : Prop extends a.Valid where
  linear : a.linear
  fixed : log 5 ≤ a.g
  ratio : K * rise a ≤ a.g
  grid : a.depth ≤ log n
  roof : log n ≤ exp (rise a)

namespace Gear

variable {a : Pad ℝ} {K n : ℕ} (v : Gear K a n)
include v

lemma rhythm : log (drum a) ∈ Set.Icc (2*a.g) (3*a.g) := by
  have p := digit_pos v.toValid
  have q := log_pos (by norm_num : (1:ℝ) < 5)
  rw [drum,Nat.cast_pow,log_pow]
  constructor
  · exact (div_le_iff₀ q).mp (Nat.le_ceil _)
  have f := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*a.g/log 5)).le q.le
  rw [add_mul,div_mul_cancel₀ _ q.ne'] at f
  linarith [v.fixed]

lemma capacity :
    count a * log (drum a) ∈ Set.Icc a.size (3*a.size) := by
  have p := digit_pos v.toValid
  rw [size,mul_left_comm]
  obtain ⟨lo,hi⟩ := v.rhythm
  constructor <;> gcongr
  linarith

lemma deep : Stage.DeepRange K (rise a) n (drum a) (count a) := by
  have h := v.toValid
  exact
    { ylarge := v.ratio.trans ((digit_le h).trans ((size_le h).trans v.grid))
      ymax := v.roof
      power := ⟨_,rfl⟩
      large := le_trans v.ratio (by linarith [v.rhythm.1,digit_pos h])
      nonempty := many h
      max := v.capacity.2.trans ((show 3*a.size ≤ a.depth by
        linarith [h.depth,h.margin,size_pos h]).trans (v.grid.trans v.roof)) }

lemma negative [NeZero a.radix] :
    Stage.Negative K (rise a) (drum a) (count a) (words a) a.shift := by
  have h := v.toValid
  refine ⟨(log_word a).le.trans (by linarith [v.capacity.1,size_pos h]),?_⟩
  let e := (finProdFinEquiv (m:=a.layers) (n:=a.digits)).symm
  let read (w : a.Word) (i : Fin (count a)) := w (e i).1 (e i).2
  obtain ⟨c,p,g⟩ := v.linear
  have pos : 0 < (drum a : ℝ) := by unfold drum; positivity
  refine ⟨fun w i => (read w i).val,fun i => c (e i).1 (e i).2,?_,?_,?_⟩
  · intro w i
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    have lo : ((read w i).val : ℝ) ≤ exp a.g := by
      rw [Pad.g,exp_log (by exact_mod_cast h.radix.pos)]
      exact_mod_cast (read w i).isLt.le
    rw [← exp_log pos,← exp_add]
    exact lo.trans (exp_le_exp.mpr (by linarith [v.ratio,v.rhythm.1]))
  · intro i
    refine (mul_le_mul_of_nonneg_left (p (e i).1 (e i).2) pos.le).trans ?_
    rw [← exp_log pos,← exp_add,exp_le_exp]
    linarith [v.ratio,v.rhythm.2,digit_pos h]
  · intro z
    refine (g z).trans ?_
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e.symm _ _ (by intro i; simp [read])

lemma row_size : a.digits * a.g ≤ a.size := by
  have lo : (1:ℝ) ≤ a.layers := by exact_mod_cast v.layers
  have := digit_pos v.toValid
  rw [Pad.size,mul_assoc]
  exact le_mul_of_one_le_left (by positivity) lo

lemma scale {θ : Fin a.digits → ℝ} (g : a.permits θ) (j : Fin a.digits) :
    a.radix * |θ j| ≤ n * exp (rise a) := by
  refine (mul_le_mul_of_nonneg_left (g j) (Nat.cast_nonneg a.radix)).trans ?_
  have p : 0 < (n:ℝ) := by
    by_contra! t
    have z := le_antisymm t (Nat.cast_nonneg _)
    have q := (depth_pos v.toValid).trans_le v.grid
    simp [z] at q
  rw [← exp_log p, ← exp_log (by exact_mod_cast v.radix.pos : 0 < (a.radix:ℝ)),
    ← exp_add, ← exp_add, exp_le_exp]
  change a.g + _ ≤ _
  have : 0 ≤ rise a := sqrt_nonneg _
  linarith [v.depth,v.margin,v.grid,digit_le v.toValid,digit_pos v.toValid]

end Gear

variable [Scope]

lemma Chart.gear {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ}
    (c : Chart T a) (K : ℕ) {n : ∀ [Tick], ℕ}
    (g : Often (a.depth ≤ log n ∧ log n ≤ a.depth+1)) :
    Often (Gear K a n) := by
  have lp : 0 < glim a.g := by pulse [c.valid]; exact digit_pos
  have d := c.tall.mono (c.tiny.lt lp.le).le
  have e : Huge (glim (rise a)).exp := by
    refine c.tall.mono ?_; pulse; linarith [add_one_le_exp (rise a)]
  have lin : Often a.linear := c.deep.linear
  have ul := c.upper.add e.2
  pulse [c.valid,lin,(limited_std (log 5)).lt d, (limited_std (K:ℝ)).mul_ltO c.tiny
    |>.lt lp.le, g, ul.lt e.pos.le] with h l f k g b
  exact ⟨h,l,f.le,k.le,g.1,g.2.trans b.le⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
