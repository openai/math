module

public import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Certificate
public import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Dart
public import OAI.NumberTheory.Langlands.AG.BundTensor

/-!
# Grade identities for the normal polynomial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory Limits

variable {k : Type} [CommRing k]


variable {n : ℕ} {E : Type} {w : List (Step n E)} {a : Mosaic w}
  {C : Space k} (f : C ⟶ a.velvet k)

open BK Finset

lemma rank_grade (b : a.Block) (i : b.val.Edge) :
    (grade f b i).obj.HasRank (b.val.wt i) :=
  (FlagB.hasRank_Gr ..).pull _

lemma cl_pile :
    cl (pile f) = ∑ b, ∑ i, ∑ j ∈ Ioi i, hom (cl (grade f b i)) (cl (grade f b j)) :=
  (QC.cl_qsum_of_family
    (M := seam f f)
    (r := fun b => FlagShape.dim b.val.wt)
    (fun _ _ _ => rank_comparand ..)).trans
      (sum_congr rfl fun b _ => FlagB.cl_pull_lower _ _ (seat f b))

private lemma cl_column :
    cl ⟨QC.column C (Fin n), (QC.hasRank_column ..).isBundle⟩ = n • cl (Bund.unit C) := by
  have hu : (QC.unit C).HasRank 1 := (QC.Line.one C).isLine
  let g : QC.column C (Fin n) ⟶ QC.qsum (fun _ : Fin n => QC.unit C) :=
    QC.Hom.mk' (fun _ => LinearMap.id) (fun _ _ _ => rfl)
  have := QC.isIso_of_app_bijective g fun _ _ => Function.bijective_id
  refine (BK.iso (asIso g)).trans
    ((QC.cl_qsum_of_family (fun _ => hu)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin]
  rfl

lemma sum_cl_grade (b : a.Block) :
    ∑ i, cl (grade f b i) = n • cl (Bund.unit C) := by
  let e := seat f b
  let g := (QC.pull e).map (FlagB.ι _ _ 0)
  have := QC.isIso_of_app_bijective g (fun _ c =>
    ⟨FlagB.injective_ι .., fun v => ⟨⟨v, show v ∈ (e.app c).2.F 0 from ((e.app c).2.zero.symm ▸ trivial)⟩, rfl⟩⟩)
  rw [← cl_column]
  have eq := congrArg (BK.pull e) (FlagB.cl_F (Rialto.warpBundle k n) b.val.wt 0)
  simp only [pull_cl, map_sum, Fin.zero_le, filter_true] at eq
  have h := asIso g
  exact eq.symm.trans (BK.iso h)

lemma complement_line (b : a.Block) (i : b.val.Edge) (hi : b.val.wt i + 1 = n) :
    ∃ L : QC.Line C, cl (grade f b i) +
      cl ⟨L.sheaf, L.isLine.isBundle⟩ = n • cl (Bund.unit C) := by
  let t := univ.erase i
  have r : ∑ j : t, b.val.wt j.val = 1 := by
    have : b.val.wt i + ∑ j ∈ t, b.val.wt j = n :=
      (add_sum_erase _ _ (mem_univ i)).trans (a.total b.val b.property)
    rw [← sum_attach] at this
    rw [attach_eq_univ] at this
    omega
  have h (j : t) := rank_grade f b j.val
  have rank : (QC.qsum (fun j : t => (grade f b j.val).obj)).HasRank 1 :=
    r ▸ QC.HasRank.qsum_of_family h
  refine ⟨⟨_,rank⟩, ?_⟩
  refine (congrArg (_ + ·) (QC.cl_qsum_of_family h)).trans ?_
  rw [← sum_cl_grade f b, ← add_sum_erase _ _ (mem_univ i), ← sum_attach t]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Linen
