module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Rank
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Bus

/-!
# The layer bus, dry and wet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith}

theorem d_push_monic (A B : R.Bundle) {f : Mor A.obj B.obj}
    (h : f.Monic) (x : A.Cut) : A.d x ≤ B.d ((A.map B f).push x) := by
  unfold Bundle.d
  refine iSup_le fun u => iSup_le fun he =>
    le_iSup₂_of_le (f.push u) (by rw [A.fiber_push B, he]) ?_
  rw [R.deg_push_of_monic h]

namespace Bus

variable {n : ℕ} {X X' : Fin n → R.Bundle} (b : Bus X) (c : Bus X')
  (v : R.Place) (a d : ℝ)

@[instance_reducible]
def dry : Banks (fun i => (X i).gen) b.Y.gen where
  put i := (X i).map b.Y (b.bank.put i)
  pop i := b.Y.map (X i) (b.bank.pop i)
  self i := by rw [Bundle.map_seq_map, b.bank.self, Bundle.map_aid]
  diff h := by rw [Bundle.map_seq_map, b.bank.diff h, Bundle.map_zero]

@[instance_reducible]
def wet : Banks (fun i => v.reduce a d (X i).obj) (v.reduce a d b.Y.obj) where
  put i := (v.reduce a d).map (b.bank.put i)
  pop i := (v.reduce a d).map (b.bank.pop i)
  self i := by rw [← AF.map_seq, b.bank.self, AF.map_aid]
  diff h := by rw [← AF.map_seq, b.bank.diff h, AF.map_zero]

theorem equal_dry : b.dry.Equal :=
  b.dry.equal ((len R.G).sb_bot _) fun i x => (len R.G).sb_push_monic (b.dry.monic i) x

theorem equal_wet : (b.wet v a d).Equal :=
  (b.wet v a d).equal (R.deg_bot _) fun i x => R.deg_push_of_monic ((b.wet v a d).monic i) x

theorem map_dry (f : ∀ i, Mor (X i).obj (X' i).obj) (x) :
    (b.Y.map c.Y (b.map c f)).push (b.dry.cash x) =
      c.dry.cash (fun i => ((X i).map (X' i) (f i)).push (x i)) :=
  b.dry.push_cash c.dry _ _ (fun i => by
    simp only [dry, Bundle.map_seq_map, put_map]) x

theorem map_wet (f : ∀ i, Mor (X i).obj (X' i).obj) (x) :
    ((v.reduce a d).map (b.map c f)).push ((b.wet v a d).cash x) =
      (c.wet v a d).cash (fun i => ((v.reduce a d).map (f i)).push (x i)) :=
  (b.wet v a d).push_cash _ _ _ (fun i => by
    simp only [wet, ← AF.map_seq, put_map]) x

theorem sp_cash {v : R.Place} (s : Specialization v) [s.Good] (x) :
    s.sp a d b.Y (b.dry.cash x) =
      (b.wet v a d).cash (fun i => s.sp a d (X i) (x i)) := by
  symm
  apply eq_of_le_of_rk_ge
  · exact Finset.sup_le fun i _ =>
      s.push_sp_le a d (X i) b.Y (b.bank.put i) (b.dry.into x i)
  · rw [s.rk_sp, b.equal_dry, Finset.mul_sum, b.equal_wet]
    simp only [Specialization.rk_sp, le_refl]

theorem fare (x : ∀ i, (X i).Cut) (r : Fin n → ℝ)
    (h : ∀ i, (r i : EReal) ≤ (X i).d (x i)) :
    ((∑ i, r i : ℝ) : EReal) ≤ b.Y.d (b.dry.cash x) := by
  refine b.dry.count x r (fun u z => (z : EReal) ≤ b.Y.d u) ?_ ?_ ?_
  · rw [b.Y.d_bot, EReal.coe_zero]
  · intro u v e e' hd hu hv
    rw [EReal.coe_add]
    refine (add_le_add hu hv).trans ?_
    simpa only [hd, b.Y.d_bot, add_zero] using b.Y.d_add_d_le u v
  · exact fun i => (h i).trans (d_push_monic (X i) b.Y (b.bank.monic i) _)

end Bus

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
