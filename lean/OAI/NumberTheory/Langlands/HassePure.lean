module

public import OAI.NumberTheory.Langlands.Hasse
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Front
import OAI.NumberTheory.Langlands.AG.ChartedCut
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Proper cuts preserve purity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open LatticeModifications

open Space GD _root_.CategoryTheory

variable {k : Type} [Field k] {X Y : Space k} [ChartDimAPI k]
  {E : QC X} {n : ℤ} {r : ℕ}

lemma Charted.dimLE_of_pure (hx : Charted X)
    (h : ∀ x : X.Pt, IsMin x → HasDim x n) : DimLE X n := by
  have := hx.quasiSober
  apply dim_le_iff.mpr
  intro x
  obtain ⟨y,min,le⟩ := pt_exists_isMin x
  rw [← h y min]
  exact_mod_cast dimCl_le le

lemma Charted.pure_cut (hx : Charted X)
    (h : ∀ x : X.Pt, IsMin x → HasDim x (n+r))
    (hr : E.HasRank r) (s : E.Sec) (f : Y ⟶ X) (hf : ClosedImm f)
    (eq : Set.range (ptMap f) = s.zeroSet)
    (le : DimLE Y n) :
    ∀ y : Y.Pt, IsMin y → HasDim y n := by
  intro y my
  apply le_antisymm (dim_le_iff.mp le y)
  obtain neg | nn := lt_or_ge n 0
  · rw [dimBound_neg neg]
    exact bot_le
  lift n to ℕ using nn
  have := hx.quasiSober
  obtain ⟨x,mx,l⟩ := pt_exists_isMin (ptMap f y)
  obtain ⟨z,hz,-,zy,d⟩ := hx.cut hr l (show _ ∈ s.zeroSet by rw [← eq]; exact ⟨_,rfl⟩)
  rw [← eq] at hz
  obtain ⟨z,rfl⟩ := hz
  have lz : z ≤ y := hf.pt.isInducing.specializes_iff.mp zy
  rw [dimCl_of_closedEmbedding hf.pt,
    le_antisymm (dimCl_le (my lz)) (dimCl_le lz)] at d
  specialize h x mx
  rw [HasDim, ← Nat.cast_add, dimBound_natCast] at h
  rw [show dimCl x = n + (r : ℕ∞) by exact_mod_cast h] at d
  rw [dimBound_natCast]
  exact_mod_cast (ENat.add_le_add_iff_right (by simp)).mp d

lemma GD.Pixel.range_narrow_pure {G : GD X} {t u : G.Pixel} (hx : Charted X)
    (h : t ≤ u) :
    Set.range (ptMap (narrow h)) = ptMap u.inc ⁻¹' t.set := by
  rw [← t.range]
  change _ = _ ⁻¹' Set.range (ptMap (narrow h ≫ u.inc))
  rw [ptMap_comp', Set.range_comp, Set.preimage_image_eq]
  exact (Sampling.Hasse.inc_closed hx u).pt.injective

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse
open AG Space GD

variable {k : Type} [Field k] {X : Space k} [ChartDimAPI k]
  {G : GD X} {s : G.Pixel} {n : ℤ} {r : ℕ} {H : Hasse s r}

lemma Proper.pure (hx : Charted X)
    (pure : ∀ x : s.space.Pt, IsMin x → HasDim x (n+r))
    (h : H.Proper n) (i : Fin (r+1)) :
    ∀ x : (H.step i).space.Pt, IsMin x → HasDim x (n+r-i.val) := by
  obtain ⟨i,hi⟩ := i
  dsimp only
  induction i with
  | zero =>
    rw [h.start,Nat.cast_zero,sub_zero]
    exact pure
  | succ i ih =>
    have sub := h.anti (Nat.le_succ i)
    let j : Fin (r+1) := ⟨i, by omega⟩
    apply (stage hx (H.step i)).pure_cut _
      (H.L.pull (Pixel.down (H.sub i))).isLine (H.sec j)
      _ (narrow_closed hx sub)
    · rw [Pixel.range_narrow_pure hx]
      exact h.zero j
    · exact h.dim ⟨i+1, hi⟩
    · rw [Nat.cast_succ, ← sub_sub, Nat.cast_one, sub_add_cancel]
      exact ih j.isLt

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse
