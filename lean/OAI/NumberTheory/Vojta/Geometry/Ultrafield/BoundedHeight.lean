module

public import OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# Height-bounded subfield of an ultraproduct

A scale of interest is the height of a sequence tending to infinity.
Sequences of height big-O of the given scale form a subfield.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Ultrafield

open Filter OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, CharZero (F i)]

private def cheap (H : ι → ℝ) (x : Ultrafield u F) : Prop :=
  ∃ C, ∀ᶠ i in u, height (x.rep i) ≤ C * H i

variable {H : ι → ℝ}

private lemma cheap_mk (a : ∀ i, F i) :
    cheap H (mk (u := u) a) ↔ ∃ C, ∀ᶠ i in u, height (a i) ≤ C * H i :=
  exists_congr fun _ => eventually_congr ((eventually_rep_mk u a).mono fun _ h => by rw [h])

variable [∀ i, Algebra.IsAlgebraic ℚ (F i)]

public section

/-- Subfield of sequences of height big-O of the given scale. -/
def bddHeight (h : Tendsto H u atTop) : Subfield (Ultrafield u F) where
  carrier := {x | cheap H x}
  zero_mem' := by
    rw [← map_zero mk]
    exact (cheap_mk _).mpr ⟨0, .of_forall fun _ => by simp⟩
  one_mem' := by
    rw [← map_one mk]
    exact (cheap_mk _).mpr ⟨0, .of_forall fun _ => by simp⟩
  neg_mem' := by
    rintro a ⟨C, ha⟩
    rw [← mk_rep a, ← map_neg]
    exact (cheap_mk _).mpr ⟨C, by simpa only [Pi.neg_apply, height_neg]⟩
  inv_mem' := by
    rintro a ⟨C, ha⟩
    rw [← mk_rep a, ← mk_inv]
    exact (cheap_mk _).mpr ⟨C, by simpa only [Pi.inv_apply, height_inv]⟩
  mul_mem' := by
    rintro a b ⟨C, ha⟩ ⟨D, hb⟩
    rw [← mk_rep a, ← mk_rep b, ← map_mul]
    refine (cheap_mk _).mpr ⟨C + D, ?_⟩
    filter_upwards [ha, hb] with i hai hbi
    rw [add_mul]
    exact (height_mul_le ..).trans (add_le_add hai hbi)
  add_mem' := by
    rintro a b ⟨C, ha⟩ ⟨D, hb⟩
    rw [← mk_rep a, ← mk_rep b, ← map_add]
    refine (cheap_mk _).mpr ⟨1 + (C + D), ?_⟩
    filter_upwards [ha, hb, h.eventually (eventually_ge_atTop (Real.log 2))] with i hai hbi hi
    rw [add_mul, one_mul, add_mul]
    exact (height_add_le ..).trans (add_le_add hi (add_le_add hai hbi))

lemma mem_bddHeight {h : Tendsto H u atTop} {x : Ultrafield u F} :
    x ∈ bddHeight h ↔ ∃ C, ∀ᶠ i in u, height (x.rep i) ≤ C * H i :=
  Iff.rfl

lemma mk_mem_bddHeight {h : Tendsto H u atTop} {a : ∀ i, F i} :
    mk a ∈ bddHeight h ↔ ∃ C, ∀ᶠ i in u, height (a i) ≤ C * H i :=
  cheap_mk _

end

end OAI.NumberTheory.Vojta.Geometry.Ultrafield
