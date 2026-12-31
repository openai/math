module

public import OAI.NumberTheory.Langlands.OrdersMarks
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Generation

/-!
# Pointwise multiplier criterion for the power orders

In the ideal-inclusion test (eq:divisortest of Paper 3), requiring
multiplication carry *sections* of the source ideal to sections of the target,
on the given test, suffices: it then carries the ideal sheaves likewise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Marking

open FundamentalCurve Sites Display

variable {k : Type} [CommRing k] {D : Display k}
variable {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
variable {P : Permission Z}
variable (M : P.Marking Y D) (h : ∀ i, (M i).Fracs)

/-- Product of the ordinary pre-fractionation ideals. Used when p fits s and is
nonnegative. -/
def ordinary (s : P.Support Y) (p : P.Dvs Y) : D.Eqn :=
  ∏ i, (M i).ord (.bulge (s i).val (i.proj Y p).val)

private lemma frac_prod (U : D.Patch) {I : Type} [Fintype I] (f : I → D.Eqn) :
    (∏ i, f i).frac U = ∏ i, (f i).frac U := by
  let φ : D.Eqn →* Frac U := ⟨⟨fun a => a.frac U, Eqn.frac_one⟩, Eqn.frac_mul⟩
  exact map_prod φ f Finset.univ

include h

lemma ideal_of_nonneg {s : P.Support Y} {p : P.Dvs Y}
    (fit : M.orders.Fits s p) (nn : 0 ≤ p) :
    M.orders.ideal s p = (M.ordinary s p).frac (M.orders.patch s) := by
  rw [ordinary, frac_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hn : 0 ≤ i.proj Y p := (map_zero (i.proj Y)).symm.trans_le (i.proj_mono Y nn)
  change ((M i).frac (s i).val (i.proj Y p).val).image _ = _
  rw [(h i).frac_nonneg (fit i) (show 0 ≤ (i.proj Y p).val from hn)]
  exact Frac.image_frac _ _

lemma m_eq (s : P.Support Y) :
    M.orders.M s = (M.ordinary s 0).frac (M.orders.patch s) :=
  M.ideal_of_nonneg h (p := 0) (by
    rw [fits]
    intro i
    rw [map_zero]
    change tsupport (0 : i.Space Y → ℝ) ⊆ _
    simp) le_rfl

lemma bound_iff (s : P.Support Y) (p : P.Dvs Y)
    (X : D.Test) (x : M.orders.O s X) :
    M.orders.Bound s p X x ↔ M.orders.Fits s p ∧
      ∀ y ∈ (M.orders.M s).on X, Reg.val x * y ∈ (M.orders.ideal s p).on X := by
  refine ⟨fun b => ⟨b.fit, fun _ => b.mult.mul_mem⟩, fun ⟨fit, on⟩ => ⟨fit, ?_⟩⟩
  rw [M.m_eq h] at on ⊢
  exact (Eqn.frac_generatedAt _ _ _).multiplies on

lemma bound_iff_ordinary (s : P.Support Y) (p : P.Dvs Y)
    (X : D.Test) (x : M.orders.O s X) :
    M.orders.Bound s p X x ↔ M.orders.Fits s p ∧
      ∀ y ∈ (M.ordinary s 0).on X,
        Reg.val x * algebraMap _ _ y ∈ (M.orders.ideal s p).on X := by
  rw [← Eqn.frac_multiplies, ← M.m_eq h]
  exact ⟨fun b => ⟨b.fit, b.mult⟩, fun ⟨f, g⟩ => ⟨f, g⟩⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Marking
