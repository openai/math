module

public import OAI.NumberTheory.Langlands.GradingDefs
public import OAI.NumberTheory.Langlands.Shares
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Products and rescaling of grade systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeSys

open Combinatorics.Langlands

section Pi

variable {ι : Type*} [Fintype ι] (S : ι → GradeSys)

/-- Finite product, ranked by sum. -/
@[reducible]
def pi : GradeSys where
  win w := ⟨∀ i, (S i).win w⟩
  mass := ∑ i, (S i).mass
  rk_top w := by simp [rk_pi, rk_top]
  pref w t i := (S i).pref w t
  pref_mono w _ _ h i := (S i).pref_mono w h
  pref_zero w := funext (fun i => (S i).pref_zero w)
  pref_full w := funext (fun i => (S i).pref_full w)
  layer a v x i := (S i).layer a v (x i)
  layer_top h := funext (fun i => (S i).layer_top h)
  layer_mono h _ _ hx i := (S i).layer_mono h (hx i)
  layer_refl x := funext (fun i => (S i).layer_refl (x i))
  layer_layer h h' x := funext (fun i => (S i).layer_layer h h' (x i))
  layer_anti h h' hab x i := (S i).layer_anti h h' hab (x i)
  len_layer h x := by
    simp only [rk_pi, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (S i).len_layer h (x i)

end Pi

variable (S : GradeSys)

/-- Rescale all ranks by a common factor. -/
@[reducible]
def weight (c : PosReal) : GradeSys where
  win w := ⟨Weight c (S.win w)⟩
  mass := c * S.mass
  rk_top w := by simp [rk_top]
  pref w t := ⟨S.pref w t⟩
  pref_mono w _ _ h := S.pref_mono w h
  pref_zero w := Weight.ext (S.pref_zero w)
  pref_full w := Weight.ext (S.pref_full w)
  layer a v x := ⟨S.layer a v x.val⟩
  layer_top h := Weight.ext (S.layer_top h)
  layer_mono h _ _ hx := S.layer_mono h hx
  layer_refl x := Weight.ext (S.layer_refl x.val)
  layer_layer h h' x := Weight.ext (S.layer_layer h h' x.val)
  layer_anti h h' hab x := S.layer_anti h h' hab x.val
  len_layer h x := by
    simp only [Weight.rk_def, Weight.val_inf]
    rw [mul_left_comm, S.len_layer h, ← mul_sub, mul_left_comm]

/-- Repeat the same system with various weights. -/
@[reducible]
def power (B : Shares) : GradeSys := pi fun i : B => S.weight (B.wt i)

theorem mass_power (B : Shares) :
    (S.power B).mass = B.total * S.mass := B.avg_const _

end OAI.NumberTheory.Langlands.GradeSys
