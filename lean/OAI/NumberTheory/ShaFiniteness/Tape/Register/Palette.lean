module

public import OAI.NumberTheory.ShaFiniteness.Tape.Register.Band
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks

/-!
# Partition of the register by periodic bands
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D}

variable (t : Tape S) [t.Register] (q : Nat.Primes) {w : ℝ}

private theorem cell_fits (hw : 0 < w) (m : ℕ) [NeZero m] : w ≤ m*w :=
  le_mul_of_one_le_left hw.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))

theorem len_cell (hw : 0 < w) (m : ℕ) [NeZero m] (a) :
    len (t.band q (m*w) a w) = 1 / (m : ℝ) := by
  rw [t.len_band q a (hw.trans_le (cell_fits hw m)) (cell_fits hw m) hw.le]
  field_simp

def palette (hw : 0 < w) (m : ℕ) [NeZero m] : Blocks t.Cut (Fin m) where
  block i := t.band q (m*w) (i.val*w) w
  cover := by
    apply top_unique
    refine (t.band_full q 0 (p := m*w) (hw.trans_le (cell_fits hw m))).ge.trans ?_
    apply t.band_bound _ _ hw.le
    intro i hi
    rw [zero_add]
    exact le_iSup (fun i : Fin m => t.band q (m*w) (i.val*w) w) ⟨i,hi⟩
  mass := by
    simp [t.len_cell q hw m, t.total_cut, (show (m : ℝ) ≠ 0 by exact_mod_cast NeZero.ne m)]

variable (hw : 0 < w) {m : ℕ} [NeZero m]

lemma palette_block (i : Fin m) :
    (t.palette q hw m).block i = t.band q (m*w) (i.val*w) w := rfl

lemma palette_split [t.Saturation] {X} (hX : t.Cheap X) : (t.palette q hw m).Split X := by
  let b := t.palette q hw m
  apply rank_eq (b.glue_le (fun _ => inf_le_right))
  rw [b.len_glue]
  have h : len X = ∑ i, len (b.block i) * len X := by
    rw [← Finset.sum_mul, b.mass, t.total_cut, one_mul]
  exact h.le.trans (Finset.sum_le_sum fun _ _ => t.band_inf_cheap q _
    (hw.trans_le (cell_fits hw m)) (cell_fits hw m) hw.le hX)

lemma band_cell (n : ℕ) :
    t.band q (m*w) (n*w) w = (t.palette q hw m).block (Fin.ofNat m n) := by
  have e : Function.Periodic (fun n : ℕ => t.band q (m*w) (n*w) w) m := fun n => by
    beta_reduce
    rw [Nat.cast_add, add_mul, band_period]
  exact (e.map_mod_nat n).symm

lemma palette_shift (i : Fin m) :
    (t.act (D.pow q w)).map ((t.palette q hw m).block i) =
      (t.palette q hw m).block (i + Fin.ofNat m 1) := by
  have h : i + Fin.ofNat m 1 = Fin.ofNat m (i.val + 1) :=
    Fin.ext (Nat.add_mod_mod ..)
  rw [h, ← band_cell, Nat.cast_add, Nat.cast_one, add_mul, one_mul, palette_block, band_shift]

lemma palette_speed {f : D.R} (hf : f.Good D.n) {k : ℕ} (hc : f.cost D.n ≤ k*w)
    (i : Fin m) {X}
    (h : ∀ a : ℕ, a ≤ k → (t.palette q hw m).block (Fin.ofNat m (i.val+a)) ≤ X) :
    (t.act f).map ((t.palette q hw m).block i) ≤ X := by
  have h' : w + f.cost D.n ≤ k.succ * w := by rw [Nat.cast_succ]; linarith
  refine (t.band_spread q _ _ hf h').trans (t.band_bound q _ hw.le ?_)
  intro a ha
  rw [← add_mul, ← Nat.cast_add, t.band_cell q hw]
  exact h a (Nat.le_of_lt_succ ha)

end OAI.NumberTheory.ShaFiniteness.Tape
