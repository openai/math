module

public import OAI.NumberTheory.Langlands.BZ.Lower
import OAI.NumberTheory.Langlands.SmRep.InductionExact
import OAI.NumberTheory.Langlands.SmRep.Pull
import OAI.NumberTheory.Langlands.SmRep.TensorBasic
import OAI.NumberTheory.Langlands.SmRep.TwistBasic

/-!
# Maps of inductions; surjectivity of evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open Function _root_.Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {a b n : ℕ}
variable (h : a + b = n)

omit [LocalFld K] [IsUltrametricDist K] in
lemma isClosedEmbedding_parabolic :
    IsClosedEmbedding (((Blocks.bin a b h).parabolic K).subtypeₜ) :=
  (Blocks.isClosed_parabolic ..).isClosedEmbedding_subtypeVal

section Induction

variable {σ σ' σ'' : SmRep (MGL a K × MGL b K)}

lemma indEval_surjective (σ : SmRep (MGL a K × MGL b K)) (g : MGL n K) :
    Surjective (indEval h σ g) :=
  (inflate h σ).evalInd_surjective (isClosedEmbedding_parabolic h).isInducing g

lemma nontrivial_ind (σ : SmRep (MGL a K × MGL b K)) :
    Nontrivial (ind a b h σ) ↔ Nontrivial σ :=
  (inflate h σ).nontrivial_ind_iff (isClosedEmbedding_parabolic h).isInducing

@[no_expose]
def indMap (f : σ.Hom σ') : (ind a b h σ).Hom (ind a b h σ') :=
  ((f.twist deltaHalf).pull (projHom a b h)).ind _

lemma indEval_indMap (f : σ.Hom σ') (g : MGL n K) (v : ind a b h σ) :
    indEval h σ' g (indMap h f v) = f (indEval h σ g v) := by
  rfl

lemma indMap_injective {f : σ.Hom σ'} (hf : Injective f) :
    Injective (indMap h f) :=
  ((f.twist deltaHalf).pull (projHom a b h)).injective_ind _ hf

lemma indMap_surjective {f : σ.Hom σ'} (hf : Surjective f) :
    Surjective (indMap h f) :=
  ((f.twist deltaHalf).pull (projHom a b h)).surjective_ind (isClosedEmbedding_parabolic h) hf

lemma indMap_id (σ : SmRep (MGL a K × MGL b K)) :
    indMap h (.id σ) = .id _ := by
  rfl

lemma indMap_comp (f' : σ'.Hom σ'') (f : σ.Hom σ') :
    indMap h (f'.comp f) = (indMap h f').comp (indMap h f) := by
  rfl

lemma _root_.OAI.NumberTheory.Langlands.SmRep.IsIso.bzInd (he : σ.IsIso σ') :
    (ind a b h σ).IsIso (ind a b h σ') :=
  ((he.twist deltaHalf).pull (projHom a b h)).ind _

end Induction

variable {π π' π'' : SmRep (MGL a K)} {τ τ' τ'' : SmRep (MGL b K)}

section Evaluation

variable (π τ)

lemma prodEval_surjective (g : MGL n K) : Surjective (prodEval h π τ g) :=
  indEval_surjective h (π.outer τ) g

lemma lowerEval_surjective (g : MGL n K) : Surjective (lowerEval h π τ g) :=
  (TensorProduct.comm ..).surjective.comp (prodEval_surjective _ τ π _)

lemma nontrivial_prodAt :
    Nontrivial (prodAt h π τ) ↔ Nontrivial π ∧ Nontrivial τ :=
  (nontrivial_ind h (π.outer τ)).trans (π.nontrivial_outer τ)

lemma nontrivial_lowerProdAt :
    Nontrivial (lowerProdAt h π τ) ↔ Nontrivial π ∧ Nontrivial τ :=
  (nontrivial_prodAt _ τ π).trans and_comm

end Evaluation

@[no_expose]
def prodMap (f : π.Hom π') (k : τ.Hom τ') :
    (prodAt h π τ).Hom (prodAt h π' τ') :=
  indMap h (f.outer k)

lemma prodEval_prodMap (f : π.Hom π') (k : τ.Hom τ') (g : MGL n K) (v : prodAt h π τ) :
    prodEval h π' τ' g (prodMap h f k v) =
      TensorProduct.map f.toLinearMap k.toLinearMap (prodEval h π τ g v) := by
  rfl

lemma prodMap_injective {f : π.Hom π'} {k : τ.Hom τ'} (hf : Injective f) (hk : Injective k) :
    Injective (prodMap h f k) :=
  indMap_injective h (SmRep.Hom.outer_injective hf hk)

lemma prodMap_surjective {f : π.Hom π'} {k : τ.Hom τ'} (hf : Surjective f) (hk : Surjective k) :
    Surjective (prodMap h f k) :=
  indMap_surjective h (SmRep.Hom.outer_surjective hf hk)

variable (π τ) in
lemma prodMap_id :
    prodMap h (.id π) (.id τ) = .id _ := by
  refine SmRep.Hom.ext fun v => prodAt_ext _ _ _ fun g => ?_
  rw [prodEval_prodMap]
  change TensorProduct.map LinearMap.id LinearMap.id _ = _
  rw [TensorProduct.map_id]
  rfl

lemma prodMap_comp (f' : π'.Hom π'') (k' : τ'.Hom τ'') (f : π.Hom π') (k : τ.Hom τ') :
    prodMap h (f'.comp f) (k'.comp k) = (prodMap h f' k').comp (prodMap h f k) := by
  refine SmRep.Hom.ext fun v => prodAt_ext _ _ _ fun g => ?_
  rw [prodEval_prodMap, SmRep.Hom.comp_apply, prodEval_prodMap, prodEval_prodMap,
    TensorProduct.map_map]
  rfl

lemma _root_.OAI.NumberTheory.Langlands.SmRep.IsIso.prodAt (hp : π.IsIso π') (ht : τ.IsIso τ') :
    (prodAt h π τ).IsIso (prodAt h π' τ') :=
  (hp.outer ht).bzInd h

abbrev lowerProdMap (f : π.Hom π') (k : τ.Hom τ') :
    (lowerProdAt h π τ).Hom (lowerProdAt h π' τ') :=
  prodMap ((Nat.add_comm ..).trans h) k f

lemma lowerEval_lowerProdMap (f : π.Hom π') (k : τ.Hom τ') (g : MGL n K)
    (v : lowerProdAt h π τ) :
    lowerEval h π' τ' g (lowerProdMap h f k v) =
      TensorProduct.map f.toLinearMap k.toLinearMap (lowerEval h π τ g v) := by
  rw [lowerEval_eq, lowerEval_eq, lowerProdMap, prodEval_prodMap, TensorProduct.map_comm]

lemma lowerProdMap_injective {f : π.Hom π'} {k : τ.Hom τ'}
    (hf : Injective f) (hk : Injective k) :
    Injective (lowerProdMap h f k) :=
  prodMap_injective _ hk hf

lemma lowerProdMap_surjective {f : π.Hom π'} {k : τ.Hom τ'}
    (hf : Surjective f) (hk : Surjective k) :
    Surjective (lowerProdMap h f k) :=
  prodMap_surjective _ hk hf

variable (π τ) in
lemma lowerProdMap_id :
    lowerProdMap h (.id π) (.id τ) = .id _ :=
  prodMap_id _ _ _

lemma lowerProdMap_comp (f' : π'.Hom π'') (k' : τ'.Hom τ'') (f : π.Hom π') (k : τ.Hom τ') :
    lowerProdMap h (f'.comp f) (k'.comp k) = (lowerProdMap h f' k').comp (lowerProdMap h f k) :=
  prodMap_comp _ k' f' k f

lemma _root_.OAI.NumberTheory.Langlands.SmRep.IsIso.lowerProdAt (hp : π.IsIso π') (ht : τ.IsIso τ') :
    (lowerProdAt h π τ).IsIso (lowerProdAt h π' τ') :=
  ht.prodAt _ hp

end OAI.NumberTheory.Langlands.BZ
