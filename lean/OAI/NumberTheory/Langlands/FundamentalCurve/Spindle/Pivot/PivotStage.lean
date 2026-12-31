module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot.PivotCoh
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Studio
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Structural maps through an anchor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
namespace Pivot
variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {X Y Z : I → C} {A B E : D}
variable (p : Pivot h X A) (q : Pivot h Y B) (r : Pivot h Z E)

lemma map_swap {c d : Col} (f : c.pos ≃ d.pos) :
    (p.col c).map (p.col d) (fun i => (Col.swap f (X i)).hom) =
      (Col.swap f A).hom := by
  apply (c.pack A).ext_out
  intro i
  conv_lhs => rw [← p.map_col_inc,map_seq]
  simp only [Col.swap,Pack.iso,IsoA.refl_hom,Pack.inc_map,Mor.aid_seq]
  exact p.map_col_inc d (f i)

lemma diag :
    (p.plus p).cut (fun i => (aid (X i)).graph) = (aid A).graph := by
  simp only [← bip.range_graph]
  rw [cut_range p]
  congr 1
  simp [bip.lift,map_add,map_inl,map_inr]

lemma map_rightCol (c : Col) :
    ((p.tensor q).col c).map ((p.col c).tensor q) (fun i =>
      (c.af (tRight (Y i)) (X i)).hom) = (c.af (tRight B) A).hom := by
  apply (c.pack (A ⊗ₒ B)).ext_out
  intro i
  conv_lhs => rw [← (p.tensor q).map_col_inc,map_seq]
  simp only [tRight,Col.af,Pack.iso,IsoA.refl_hom,Pack.inc_map,Mor.aid_seq]
  change (p.tensor q).map ((p.col c).tensor q) (fun i' => ((c.pack (X i')).inc i ⊗ₐ aid _)) =
    (c.pack A).inc i ⊗ₐ aid B
  rw [map_tensor,map_aid,map_col_inc]

lemma cut_cyl [TensorRightExact D] [LengthComplete C] [LengthComplete D]
    {w : Tree} (v) (c : Col) (K : ∀ i, Studio.cut (X i) w c) :
    ((p.word (w.pair v)).col c).cut (fun i => Studio.cyl v (K i)) =
      Studio.cyl v (((p.word w).col c).cut K) := by
  unfold Studio.cyl
  rw [word,cut_push (((p.word w).col c).tensor (p.word v)),cut_tensor,cut_top]
  erw [map_inv _ _ _ _ ((p.word w).map_rightCol (p.word v) c)]

end Pivot

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
