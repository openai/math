module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tooth
import OAI.NumberTheory.Langlands.LatticeModifications.StepCost
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ticks
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Height

/-!
# The calibrated scan height
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Digit Matrix MGL Fr
attribute [local instance] degreeAPI

lemma steps {n : ℕ} (f : Fin (n+1) → ℤ) (g : Fin n → ℤ)
    (h : ∀ j, f j.succ = f j.castSucc - g j) (i) :
    f i = f 0 + ∑ j, if j.val < i.val then -g j else 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [h, ih, add_sub_assoc]
    congr 1
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> omega
    · simp

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {a : S.QuakeShape} {s : Bool} {X : l.Plate a s}

lemma toll_at (hx : X.Realized)
    {t : S.Leg → ℝ} {i k u} (hat : Cursor.At (a.arr s) p t u k i) :
    vertexDeg (X.vertex i) = vertexDeg (X.vertex 0) +
      ∑ j, (a.step j).charge * (after p (t j) u - (k+1)) := by
  rw [steps (fun h => vertexDeg (X.vertex h)) _ hx.cost_leg i,
    ← Equiv.sum_comp (a.arr s).legEquiv (fun j => (a.step j).charge * _)]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [hat j]
  split <;> ring

lemma main_read (hx : X.Realized)
    {d : S.Dial} (hd : Cursor.Ready (a.arr s) p d) (u) :
    deg (X.mainAt (Cursor.main (a.arr s) p d u)) =
      ∑ i, (after p (d.t₁ i) u - after p (d.t₃ i) u) := by
  rw [Plate.mainAt, Coil.deg_twist, Coil.deg_combine, toll_at hx (hd.read u).std,
    toll_at hx (hd.read u).dual, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  erw [Dial.std, Dial.dual, Step.charge, show (a.step i).rank = 1 from (a.arr s).rank_one _,
    Nat.cast_one, show (a.arr s).step = a.step from rfl]
  split <;> ring

lemma aux_read (hx : X.Realized)
    {d : S.Dial} (hd : Cursor.Ready (a.arr s) p d) (u i) :
    deg (X.auxAt i (Cursor.aux p d i u)) =
      after p (d.a₁ i) u - after p (d.a₂ i) u := by
  rw [← neg_sub, hd.read_aux, Plate.auxAt]
  split
  · rw [Coil.deg_twist]
    change Fr.ord ((X.aux i)⁻¹).val.transpose.det = _
    rw [det_transpose, ← deg, deg_inv, hx.cost_aux]
  · rw [deg_one,neg_zero]

lemma totals_diff (x y j : ℝ) :
    Totals p (fun u => ((after p x (u+j) - after p y (u+j) : ℤ) : ℝ)) (x-y) := by
  simp only [Int.cast_sub]
  rw [show x-y = (x-j+logP p)-(y-j+logP p) by ring]
  exact (totals_after_add ..).sub (totals_after_add ..)

public lemma scan_height (hx : X.Realized)
    {d : S.Dial} (hd : Cursor.Ready (a.arr s) p d)
    (hh : deg (Fr.rat X.mainRat) = 0)
    (b j) :
    Fr.height (X.path d b j).M =
      (Fintype.card (S.Idx b) : ℝ) * b.elim d.mainR d.auxR := by
  have tot : Totals p (fun u => deg (GeneralLinearGroup.scalar (S.Idx b)
      (Coil.amplitude d X.z b (u+j)))) ((Fintype.card (S.Idx b) : ℝ) * d.principal b) := by
    obtain ⟨z,x,h⟩ := hx
    refine ((d.totals_swing b p j).mul _).congr fun u _ => ?_
    dsimp only
    rw [funext h.z, Coil.deg_amp, Int.cast_mul, Int.cast_natCast]
  have hn : (Fintype.card (S.Idx b) : ℝ) ≠ 0 := by positivity
  rw [d.expense_eq, mul_add, mul_div_cancel₀ _ hn]
  cases b with
  | some i =>
    refine Totals.eq ((tot.add (totals_diff (p := p) (d.a₁ i) (d.a₂ i) j)).congr ?_)
    intro u _
    change _ = (deg (X.auxM d i (u+j)) : ℝ)
    rw [Plate.auxM,deg_mul,aux_read hx hd,Int.cast_add]
    rfl
  | none =>
    rw [Dial.rebate, ← Finset.sum_sub_distrib]
    refine Totals.eq ((tot.add (Totals.sum (fun i =>
      totals_diff (p := p) (d.t₁ i) (d.t₃ i) j))).congr ?_)
    intro u _
    change _ = (deg (X.mainM d (u+j)) : ℝ)
    rw [Plate.mainM, deg_mul, deg_mul, hh, zero_add, main_read hx hd,
      Int.cast_add,Int.cast_sum]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
