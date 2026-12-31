module

public import OAI.NumberTheory.Langlands.OC.Integral
public import OAI.NumberTheory.Langlands.OC.BudgetBasic
import OAI.NumberTheory.Langlands.OC.MatBasic

/-!
# Ranking space retractions

Every varying space is a Matrix-retract of an expression in the register.
A Nest witnesses this; the identities are required only along the ultrafilter.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


variable {s : Scale} {F : LField} {X Y Z W : Space s}

lemma Syntax.room (g c : ℕ) : ∃ A : Syntax, A.grade = g ∧ c ≤ A.multiplicity := by
  induction c with
  | zero =>
    induction g with
    | zero => exact ⟨.unit, rfl, Nat.zero_le _⟩
    | succ g ih =>
      obtain ⟨A,rfl,_⟩ := ih
      exact ⟨.tensor A .reg, rfl, Nat.zero_le _⟩
  | succ c ih =>
    obtain ⟨A,rfl,h⟩ := ih
    exact ⟨.bip A A rfl, max_self _, Nat.add_le_add h A.multiplicity_pos⟩

structure Nest (F : LField) (X : Space s) where
  target : Syntax
  incl : Mat X (target.space s) F
  proj : Mat (target.space s) X F
  bi : incl.Budget 0
  bp : proj.Budget 0
  split : ∀ᶠ i in s.U, incl.seq proj i = Mat.id X i

namespace Nest

lemma exists_nest (F : LField) (X : Space s) : Nonempty (Nest F X) := by
  classical
  obtain ⟨c,h⟩ := X.bound
  obtain ⟨A,ag,ac⟩ := Syntax.room X.grade c
  have nn (i) : Nonempty ((A.space s).basis i) := by
    rw [← Fintype.card_pos_iff, Syntax.card_basis]
    exact Nat.mul_pos A.multiplicity_pos (pow_pos (s.K_pos i) _)
  let f (i) : X.basis i → (A.space s).basis i := Classical.epsilon Function.Injective
  have b : (Mat.ofFn (R := F) f).Budget 0 := Mat.budget_ofFn (X := X) (Y := A.space s) ag.symm f
  refine ⟨A, _, _, b, b.transpose, ?_⟩
  filter_upwards [h] with i hi
  have e := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (X.basis i) ≤ Fintype.card ((A.space s).basis i) by
      rw [Syntax.card_basis, ag]; exact hi.trans (Nat.mul_le_mul_right _ ac))
  have k : Function.Injective (f i) := Classical.epsilon_spec ⟨_, e.some.injective⟩
  ext x y
  rw [Mat.ofFn_seq_apply, Mat.transpose_apply, Matrix.transpose_apply, Mat.ofFn_apply,
    Mat.id, Mat.ofFn_apply]
  exact if_congr (k.eq_iff.trans eq_comm) rfl rfl

def pure (s : Scale) (F : LField) (A : Syntax) : Nest F (A.space s) where
  target := A
  incl := .id _
  proj := .id _
  bi := Mat.budget_id ..
  bp := Mat.budget_id ..
  split := by rw [Mat.seq_id]; exact .of_forall fun _ ↦ rfl

variable (x : Nest F X) (y : Nest F Y) (z : Nest F Z) (w : Nest F W)

abbrev big := x.target.space s

def pair : Nest F (X.tensor Y) where
  target := x.target.tensor y.target
  incl := x.incl.tensor y.incl
  proj := x.proj.tensor y.proj
  bi := by simpa only [add_zero] using! x.bi.tensor y.bi
  bp := by simpa only [add_zero] using! x.bp.tensor y.bp
  split := by
    filter_upwards [x.split, y.split] with i hx hy
    change (x.incl.tensor y.incl).seq (x.proj.tensor y.proj) i = _
    rw [Mat.tensor_seq, ← Mat.id_tensor]
    ext
    simp only [Mat.tensor_apply, hx, hy]

def pack (M : Mat X Y F) : Mat x.big y.big F :=
  x.proj.seq (M.seq y.incl)

lemma pack_budget {M m} (h : Mat.Budget M m) : (x.pack y M).Budget m := by
  simpa only [add_zero, zero_add] using! x.bp.seq (h.seq y.bi)

lemma pack_admissible {M} (h : Mat.Admissible M) : (x.pack y M).Admissible := by
  obtain ⟨_,hm⟩ := h
  exact (x.pack_budget y hm).admissible

lemma pack_congr {M N} (h : ∀ᶠ i in s.U, M i = N i) :
    ∀ᶠ i in s.U, x.pack y M i = x.pack y N i := by
  filter_upwards [h] with i hi
  rw [pack, pack, Mat.seq_apply, Mat.seq_apply, hi]
  rfl

lemma pack_add (M N) : x.pack y (M+N) = x.pack y M + x.pack y N := by
  rw [pack, Mat.add_seq, Mat.seq_add]; rfl

lemma pack_seq (M : Mat X Y F) (N : Mat Y Z F) :
    ∀ᶠ i in s.U, (x.pack y M).seq (y.pack z N) i = x.pack z (M.seq N) i := by
  filter_upwards [y.split] with i hi
  unfold pack
  rw [Mat.seq_assoc, Mat.seq_assoc, ← Mat.seq_assoc y.incl, Mat.seq_assoc M N]
  generalize N.seq z.incl = P
  have e : ((y.incl.seq y.proj).seq P) i = P i := by
    rw [Mat.seq_apply, hi, ← Mat.seq_apply, Mat.id_seq]
  rw [Mat.seq_apply, Mat.seq_apply, e]
  rfl

lemma pack_tensor (M : Mat X Y F) (N : Mat Z W F) :
    (x.pair z).pack (y.pair w) (M.tensor N) = (x.pack y M).tensor (z.pack w N) := by
  change (x.proj.tensor z.proj).seq ((M.tensor N).seq (y.incl.tensor w.incl)) = _
  rw [Mat.tensor_seq, Mat.tensor_seq]
  rfl

lemma pack_square {M : Mat X Y F} {N : Mat x.big y.big F}
    (h : x.incl.seq N = M.seq y.incl) :
    x.pack y M = (x.pack x (.id _)).seq N := by
  rw [pack, pack, Mat.id_seq, Mat.seq_assoc, h]

end Nest
end OAI.NumberTheory.Langlands.OC
