module

public import OAI.NumberTheory.Langlands.LatticeModifications.Corr
public import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws

/-! # Correspondences as operations out of the input lattice -/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}

variable [BM (Space k)]

variable (p k n E) in
/-- Properness condition on projection from an incidence. -/
class PairProper : Prop where
  proper (u v : List (Step n E)) : BProper (pair.fst p k u v)

variable (p k u v) in
lemma pair.fst_proper [PairProper p k n E] :
    BProper (pair.fst p k u v) := PairProper.proper _ _

variable [Biv (Space k)] [ChainOrientation p k n E]

namespace Corr

/-- Class relative to the base of input lattices. -/
def rel : Corr p k u v →ₗ[ℚ] Op (pair.fst p k u v ≫ chain.src ..) :=
  Op.thenAsₗ rfl (chain.orient ..)

/-- Inverse of `rel`. -/
def ofRel : Op (pair.fst p k u v ≫ chain.src ..) →ₗ[ℚ] Corr p k u v :=
  (chain.orient ..).divide rfl

/-- Map a relative class from any space mapping properly to the incidence. -/
def ofOp {X : Space k} {i : X ⟶ latSpace p k n E} (g : X ⟶ pair p k u v)
    (h : g ≫ pair.fst .. ≫ chain.src .. = i) :
    Op i →ₗ[ℚ] Corr p k u v :=
  ofRel.comp (Op.postₗ g h)

/-- Transpose with respect to chain orientation. -/
def transpose : Corr p k u v →ₗ[ℚ] Corr p k v u :=
  (ofOp (pair.swap ..) pair.condition_src.symm).comp rel

variable [ChainOrientationLaws p k n E]

lemma rel_degree {α : Corr p k u v} {i : ℤ}
    (ha : α.HasDegree i) :
    (rel α).HasDegree (- (wordDim u : ℤ) + i) := by
  unfold rel
  rw [Op.thenAsₗ_apply]
  exact (chain.orient_strong ..).degree.thenAs ha rfl

variable [PairProper p k n E]

@[simp] lemma rel_ofRel (β : Op (pair.fst p k u v ≫ chain.src ..)) :
    rel (ofRel β) = β :=
  (chain.orient_strong ..).then_divide (pair.fst_proper ..).rep rfl β

@[simp] lemma ofRel_rel (α : Corr p k u v) : ofRel (rel α) = α :=
  (chain.orient_strong ..).divide_then (pair.fst_proper ..).rep rfl α

lemma rel_injective : Function.Injective (rel (p := p) (k := k) (u := u) (v := v)) :=
  Function.LeftInverse.injective ofRel_rel

lemma rel_ofOp {X : Space k} {i : X ⟶ latSpace p k n E} (g : X ⟶ pair p k u v)
    (h : g ≫ pair.fst .. ≫ chain.src .. = i) (β : Op i) :
    rel (ofOp g h β) = β.post g h := rel_ofRel _

lemma ofRel_degree {β : Op (pair.fst p k u v ≫ chain.src ..)} {i : ℤ}
    (hb : β.HasDegree i) :
    (ofRel β).HasDegree (i + wordDim u) := by
  rw [← sub_neg_eq_add]
  exact (chain.orient_strong ..).divide_degree (pair.fst_proper ..).rep rfl hb

lemma ofOp_degree {X : Space k} {i : X ⟶ latSpace p k n E} (g : X ⟶ pair p k u v)
    (h : g ≫ pair.fst .. ≫ chain.src .. = i)
    {β : Op i} {j : ℤ} (hb : β.HasDegree j) :
    (ofOp g h β).HasDegree (j + wordDim u) := by
  unfold ofOp
  rw [LinearMap.comp_apply, Op.postₗ_apply]
  exact ofRel_degree (hb.post _)

lemma transpose_degree {α : Corr p k u v} {i : ℤ} (ha : α.HasDegree i) :
    (transpose α).HasDegree (- (wordDim u : ℤ) + i + wordDim v) := by
  unfold transpose
  rw [LinearMap.comp_apply]
  exact ofOp_degree _ _ (rel_degree ha)

lemma rel_transpose (α : Corr p k u v) :
    rel (transpose α) = (rel α).post (pair.swap ..) pair.condition_src.symm :=
  rel_ofOp _ _ _

lemma transpose_transpose (α : Corr p k u v) : transpose (transpose α) = α := by
  apply rel_injective
  have h := (pair.fst_proper p k u v).rep.comp (chain.src_proper p k _).rep
  erw [rel_transpose, rel_transpose,
    Op.post_post (rel α) (.iso <| pair.swap ..) (.iso <| pair.swap ..) h _ _ rfl]
  exact Op.post_id _ h

end OAI.NumberTheory.Langlands.LatticeModifications.Corr
