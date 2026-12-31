module

public import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange

/-!
# Exchange with observations

These lemmas can be used e.g. when coefficients are presented by graphs of relations
between subquotients of wires in a subsystem of exact specialization.
-/

public section

namespace OAI.NumberTheory.Langlands.Obs
open scoped Ac

variable {C : Ac} {S T : RankPP C ℝ} (o : Obs S T) {X Y Z : C}

/-- Intersection with preimage specializes correctly iff sum with image does. -/
theorem exchange (f : Mor X Y) (x : S.pred X) (y : S.pred Y) :
    o.sp (x ⊓ S.pre f y) = o.sp x ⊓ T.pre f (o.sp y) ↔
    o.sp (S.map f x ⊔ y) = T.map f (o.sp x) ⊔ o.sp y := by
  have k :
      rk (o.sp (x ⊓ S.pre f y)) + rk (o.sp (S.map f x ⊔ y)) =
      rk (o.sp x ⊓ T.pre f (o.sp y)) + rk (T.map f (o.sp x) ⊔ o.sp y) := by
    calc
      _ = o.scale * (rk x + rk y) := by
        simp only [rk_sp, ← mul_add]
        exact congrArg _ (S.len.exchange f x y)
      _ = _ := by
        rw [mul_add, ← rk_sp, ← rk_sp]
        exact (T.len.exchange ..).symm
  constructor
  · intro h
    symm
    refine eq_of_le_of_rk_ge ((sup_le_sup_right (o.le_sp_map f x) _).trans (o.le_sp_sup ..)) ?_
    rw [h] at k
    exact (add_left_cancel k).le
  · intro h
    refine eq_of_le_of_rk_ge ((o.sp_inf_le ..).trans (inf_le_inf_left _ (o.sp_pre_le f y))) ?_
    rw [h] at k
    exact (add_right_cancel k).ge

/-- Flat pullback over a specializing map. -/
theorem sp_restrict (f : Mor X Y) {x : S.pred X} (hx : o.sp (S.map f x) = T.map f (o.sp x))
    {y : S.pred Y} (hy : y ≤ S.map f x) :
    o.sp (x ⊓ S.pre f y) = o.sp x ⊓ T.pre f (o.sp y) := by
  rw [o.exchange, sup_eq_left.mpr hy, ← hx, sup_eq_left.mpr (o.mono hy)]

theorem sp_image_of_base (f : Mor X Y) {x : S.pred X}
    (hx : o.sp (S.map f x) = T.map f (o.sp x))
    {u : S.pred X} (hu : u ≤ x) (hb : x ⊓ S.pre f ⊥ ≤ u) :
    o.sp (S.map f u) = T.map f (o.sp u) := by
  have hout := o.sp_restrict f hx (S.map_mono f hu)
  rw [S.pre_map, inf_comm, sup_comm, sup_inf_assoc_of_le _ hu, inf_comm _ x,
    sup_eq_left.mpr hb] at hout
  rw [hout, T.map_inf_pre, ← hx, inf_eq_right.mpr (o.mono (S.map_mono f hu))]

/-- Transport along a correspondence. Think of `z` as a graph span with input `g` and
output `h`, specializing correctly under both projections. Every input cut maps compatibly
(the specialization of its output contains the output of specialized input); for cuts containing
the inputs of output-fiber zero there is equality. -/
theorem sp_span {z : S.pred Z} (g : Mor Z X)
    (hg : o.sp (S.map g z) = T.map g (o.sp z)) (h : Mor Z Y)
    {x : S.pred X} (hx : x ≤ S.map g z) :
    T.map h (o.sp z ⊓ T.pre g (o.sp x)) ≤ o.sp (S.map h (z ⊓ S.pre g x)) ∧
    (o.sp (S.map h z) = T.map h (o.sp z) →
      S.map g (z ⊓ S.pre h ⊥) ≤ x →
      o.sp (S.map h (z ⊓ S.pre g x)) = T.map h (o.sp z ⊓ T.pre g (o.sp x))) := by
  rw [← o.sp_restrict g hg hx]
  exact ⟨o.le_sp_map .., fun hh hb => o.sp_image_of_base h hh inf_le_left
    (le_inf inf_le_left ((S.gc g _ _).mp hb))⟩

end OAI.NumberTheory.Langlands.Obs
