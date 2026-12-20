module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Path.Sort
public import OAI.NumberTheory.ShaFiniteness.Thermal.Path.Box

/-!
## Local error as a budget

Restriction to two sides of a split can only reduce the total
error by lattice sorting.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter

namespace Seg
variable {L : Type*} [Lattice L] (I : Seg L) {x : L}

lemma left_res [IsModularLattice L] (h : x ∈ I) (a) :
    (I.left h).res a = I.res a ⊓ x := by
  rw [res, res, sup_inf_assoc_of_le _ h.1, inf_assoc, inf_eq_right.mpr h.2]
  rfl

lemma right_res (h : x ∈ I) (a) : (I.right h).res a = I.res a ⊔ x := by
  rw [res, res, sup_comm _ x, ← sup_assoc, sup_eq_left.mpr h.1]
  rfl

end Seg

variable {L : Type*} [Lattice L] [BoundedOrder L]
  (v : Val L) (X Y : Track L) (I : Seg L)

/-- Prediction error in a subinterval. -/
def localErr := ∫ z, v.d1 (I.res (X z)) (I.res (Y z))

lemma int_localErr : Integrable fun z => v.d1 (I.res (X z)) (I.res (Y z)) :=
  X.cross Y (fun x y => v.d1 (I.res x) (I.res y)) (by simp) (by simp)

lemma localErr_nn : 0 ≤ localErr v X Y I := integral_nonneg fun _ => v.d1_nonneg ..

@[simp] lemma localErr_top : localErr v X Y ⊤ = error v X Y := by
  simp [localErr, error, Seg.res, Seg.top_fst, Seg.top_snd]

lemma localErr_comm : localErr v X Y I = localErr v Y X I :=
  integral_congr_ae (Eventually.of_forall fun _ => v.d1_comm ..)

lemma localErr_triangle (Z) :
    localErr v X Z I ≤ localErr v X Y I + localErr v Y Z I := by
  unfold localErr
  rw [← integral_add (int_localErr ..) (int_localErr ..)]
  exact integral_mono (int_localErr ..) ((int_localErr ..).add (int_localErr ..))
    fun _ => v.d1_triangle ..

lemma localErr_budget [IsModularLattice L] : Budget (localErr v X Y) where
  nn := localErr_nn v X Y
  split I x h := by
    unfold localErr
    rw [← integral_add (int_localErr ..) (int_localErr ..)]
    refine integral_mono ((int_localErr ..).fun_add (int_localErr ..)) (int_localErr ..) ?_
    intro z
    simp only [I.left_res h, I.right_res h]
    simpa using v.d1_sort (I.res (X z)) x (I.res (Y z)) x

lemma localErr_change {p : Param} {X Y : Track L} (bx : Boxed p X) (by' : Boxed p Y)
    (w : Val L) {b c e : ℝ} (h : ∀ J ≤ I, b * J.d v ≤ J.d w / c + e) :
    b * localErr v X Y I ≤ localErr w X Y I / c + 4 * M p * e := by
  have hi : Integrable ((strip p).indicator fun _ => e) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  rw [localErr, localErr, ← strip_const, ← integral_indicator measurableSet_Icc,
    ← integral_const_mul, ← integral_div, ← integral_add ((int_localErr ..).div_const _) hi]
  refine integral_mono ((int_localErr ..).const_mul _)
    (((int_localErr ..).div_const _).fun_add hi) ?_
  intro z
  dsimp only
  by_cases hz : z ∈ strip p
  · rw [Set.indicator_of_mem hz, Val.d1_eq_sub, Val.d1_eq_sub]
    exact h (Seg.mk (show I.res (X z) ⊓ I.res (Y z) ≤ I.res (X z) ⊔ I.res (Y z)
      from inf_le_left.trans le_sup_left))
      ⟨le_inf (I.res_mem _).1 (I.res_mem _).1, sup_le (I.res_mem _).2 (I.res_mem _).2⟩
  · simp [hz, bx.agree by' hz]

end OAI.NumberTheory.ShaFiniteness.Thermal
