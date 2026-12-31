module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits
import OAI.LinearAlgebra.Langlands.Vandermonde

/-!
# Approximating a system by products of pencils

When a system contains 1, we can choose infinitely many pencils inside so that
the product of any `n+d` distinct-indexed ones contains the `n`th power of our
system (`d` independent of `n`). Use Vandermonde combinations of a generating
set, so any `d` of them still span. To expand a product of `n` factors, write each
factor as a linear combination using only indices not previously used on that branch.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

namespace ManyUnits

open LinearAlgebra

variable (h : ManyUnits k R)
include h

/-- A sequence of units, any d positions of which span the system. -/
theorem unit_seq (X : System k R) {d : ℕ} (v : Fin d → R)
    (hv : Submodule.span k (Set.range v) = X.sub) :
    ∃ u : ℕ → Rˣ, (∀ i, (u i : R) ∈ X.sub) ∧
      ∀ f : Fin d → ℕ, Function.Injective f →
        Submodule.span k (Set.range fun j => (u (f j) : R)) = X.sub := by
  have hinf := h d v (X.span_full hv)
  let c := Set.Infinite.natEmbedding _ hinf
  let u : ℕ → Rˣ := fun i => (show IsUnit _ from (c i).prop).unit
  have hmem (i) : (u i : R) ∈ X.sub := by
    change ∑ j, (c i).val ^ j.val • v j ∈ X.sub
    exact X.sub.sum_mem fun j _ => X.sub.smul_mem _
      (hv ▸ Submodule.subset_span (Set.mem_range_self j))
  refine ⟨u, hmem, fun f hf => le_antisymm
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun _ => hmem _)) ?_⟩
  rw [← hv, Submodule.span_le, Set.range_subset_iff]
  exact Langlands.mem_of_vandermonde
    (Subtype.val_injective.comp (c.injective.comp hf)) _ v
    (fun j => Submodule.subset_span (Set.mem_range_self j))

theorem exists_unit (X : System k R) : ∃ u : Rˣ, (u : R) ∈ X.sub := by
  obtain ⟨_, v, hv⟩ := X.exists_fin
  obtain ⟨u, hu, _⟩ := h.unit_seq X v hv
  exact ⟨u 0, hu 0⟩

theorem exists_fin_units (X : System k R) :
    ∃ d, ∃ u : Fin (d + 1) → Rˣ, Submodule.span k (Set.range fun i => (u i : R)) = X.sub := by
  obtain ⟨d, v, hv⟩ := X.exists_fin
  obtain ⟨u, hu, hspan⟩ := h.unit_seq X v hv
  refine ⟨d, fun i => u i, le_antisymm
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun _ => hu _)) ?_⟩
  rw [← hspan _ Fin.val_injective]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨i.castSucc, rfl⟩)

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System

theorem normalize (X : System k R) :
    ∃ (u : Rˣ) (Y : System k R), 1 ≤ Y ∧ X = single k u * Y := by
  obtain ⟨u, hu⟩ := h.exists_unit X
  refine ⟨u, single k u⁻¹ * X, ?_, ?_⟩
  · rw [← single_one, ← inv_mul_cancel u, single_mul]
    gcongr
    exact (X.single_le u).mpr hu
  · rw [← mul_assoc, ← single_mul, mul_inv_cancel, single_one, one_mul]

theorem interpolation (X : System k R) (hX : 1 ≤ X) :
    ∃ (d : ℕ) (u : ℕ → Rˣ),
      (∀ i, pencil k (u i : R) ≤ X) ∧
      ∀ (n : ℕ) (s : Finset ℕ), n + d ≤ s.card →
        X ^ n ≤ ∏ i ∈ s, pencil k (u i : R) := by
  obtain ⟨d, v, hv⟩ := X.exists_fin
  obtain ⟨u, hu, hspan⟩ := h.unit_seq X v hv
  refine ⟨d, u, fun i => ?_, ?_⟩
  · rw [pencil_unit]
    exact sup_le hX ((X.single_le _).mpr (hu i))
  let P (i : ℕ) := pencil k (u i : R)
  change ∀ n s, _ → _ ≤ ∏ i ∈ s, P i
  intro n
  induction n with
  | zero =>
    intro s _
    rw [pow_zero]
    exact Finset.one_le_prod fun _ _ => by unfold P; rw [pencil_unit]; exact le_sup_left
  | succ n ih =>
    intro s hs
    obtain ⟨f⟩ : Nonempty (Fin d ↪ s) := Function.Embedding.nonempty_of_card_le (by
      simpa using show d ≤ s.card by omega)
    rw [pow_succ, le_def, System.sub_mul, Submodule.mul_le]
    intro x hx
    change X.sub ≤ Submodule.comap (LinearMap.mulLeft k x) _
    rw [← hspan _ (Subtype.val_injective.comp f.injective), Submodule.span_le,
      Set.range_subset_iff]
    intro j
    let i : ℕ := f j
    have hi : i ∈ s := (f j).prop
    rw [← Finset.prod_erase_mul s P hi, System.sub_mul]
    exact Submodule.mul_mem_mul (ih _ (by rw [Finset.card_erase_of_mem hi]; omega) hx)
      (Submodule.subset_span (by simp [i]))

end ManyUnits
end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
