module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tensor
public import OAI.NumberTheory.Transcendence.Groups.RSys.Sub

/-!
# Tensor products of mixed Hodge structures
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix DirectSum
open scoped Kronecker

lemma isTensorProduct_vecTensor {R m n : Type*} [CommRing R] [Finite m] [Finite n] :
    IsTensorProduct (vecTensor (R := R) (m := m) (n := n)) :=
  IsTensorProduct.of_equiv (vecTensorEquiv m n R) vecTensorEquiv_tmul

variable {n m : Type} {ι : Type*} [Add ι]
variable {S : Submodule ℂ (n → ℂ)} {T : Submodule ℂ (m → ℂ)}

lemma twistSub_vecTensor (σ : GalC) :
    twistSub σ (Submodule.map₂ vecTensor S T) =
      Submodule.map₂ vecTensor (twistSub σ S) (twistSub σ T) := by
  apply map_map₂_eq
  intro x y
  exact twist_vecTensor ..

lemma DefinedOver.map₂_vecTensor {L : Type} [Field L] [Algebra L ℂ]
    (hs : DefinedOver L (SetLike.coe S)) (ht : DefinedOver L (SetLike.coe T)) :
    DefinedOver L (SetLike.coe (Submodule.map₂ vecTensor S T)) := by
  refine definedOver_iff_twistSub.mpr (fun σ hσ => ?_)
  rw [twistSub_vecTensor, hs.twistSub_eq hσ, ht.twistSub_eq hσ]

variable {A : ι → Submodule ℂ (n → ℂ)} {B : ι → Submodule ℂ (m → ℂ)}

lemma twistSub_convSub (σ : GalC) (k) :
    twistSub σ (convSub vecTensor A B k) =
      convSub vecTensor (fun i => twistSub σ (A i)) (fun j => twistSub σ (B j)) k := by
  simp only [convSub, map_iSup, twistSub_vecTensor]

lemma conjSub_convSub (k) :
    conjSub (convSub vecTensor A B k) =
      convSub vecTensor (fun i => conjSub (A i)) (fun j => conjSub (B j)) k := by
  simp only [conjSub_eq_twistSub, twistSub_convSub]

lemma DefinedOver.convSub_vecTensor {L : Type} [Field L] [Algebra L ℂ]
    (ha : ∀ i, DefinedOver L (SetLike.coe (A i)))
    (hb : ∀ j, DefinedOver L (SetLike.coe (B j))) (k) :
    DefinedOver L (SetLike.coe (convSub vecTensor A B k)) := by
  refine definedOver_iff_twistSub.mpr (fun σ hσ => ?_)
  simp only [twistSub_convSub, (ha _).twistSub_eq hσ, (hb _).twistSub_eq hσ]

variable [Fintype n] [Fintype m]

lemma map_vecTensor {l k : Type} (f : Matrix l n ℂ) (g : Matrix k m ℂ) :
    (Submodule.map₂ vecTensor S T).map (f ⊗ₖ g).mulVecLin =
      Submodule.map₂ vecTensor (S.map f.mulVecLin) (T.map g.mulVecLin) :=
  map_map₂_eq (fun _ _ => kronecker_mulVec_vecTensor ..) S T


lemma MatStable.tens {f : Matrix n n ℂ} {g : Matrix m m ℂ}
    (hf : MatStable f S) (hg : MatStable g T) :
    MatStable (f ⊗ₖ g) (Submodule.map₂ vecTensor S T) := by
  rw [matStable_iff_map_le, map_vecTensor]
  exact Submodule.map₂_le_map₂ hf.map_le hg.map_le

variable [DecidableEq n] [DecidableEq m]

section

variable {F : HT → GL n ℂ} {G : HT → GL m ℂ}

lemma vecTensor_mem_hodgeSpace {x y i j}
    (hx : x ∈ hodgeSpace F i) (hy : y ∈ hodgeSpace G j) :
    vecTensor x y ∈ hodgeSpace (fun t => glTens (F t, G t)) (i+j) := by
  refine mem_hodgeSpace.mpr fun t => ?_
  rw [glTens_val, kronecker_mulVec_vecTensor, mem_hodgeSpace.mp hx,
    mem_hodgeSpace.mp hy, vecTensor_smul_left, map_smul, hodgeChar_add, mul_smul]

lemma convSub_le_hodgeSpace (k) :
    convSub vecTensor (hodgeSpace F) (hodgeSpace G) k ≤
      hodgeSpace (fun t => glTens (F t, G t)) k := by
  refine convSub_le ?_
  rintro i j rfl
  exact Submodule.map₂_le.mpr fun _ hx _ hy => vecTensor_mem_hodgeSpace hx hy

lemma Exhausts.tensor_space (hf : Exhausts F) (hg : Exhausts G) :
    hodgeSpace (fun t => glTens (F t, G t)) = convSub vecTensor (hodgeSpace F) (hodgeSpace G) :=
  hodgeSpace_eq_of_le (internal_convSub hf.isInternal hg.isInternal isTensorProduct_vecTensor)
    _ convSub_le_hodgeSpace


lemma Exhausts.tensor (hf : Exhausts F) (hg : Exhausts G) :
    Exhausts (fun t => glTens (F t, G t)) := by
  rw [Exhausts, hf.tensor_space hg, iSup_convSub, hf, hg]
  exact map₂_top_of_isTensorProduct isTensorProduct_vecTensor

end

namespace MHS

variable (M : MHS n) (N : MHS m)

/-- Tensor product of mixed Hodge structures. -/
@[simps]
def tens : MHS (n × m) where
  W := convSub vecTensor M.W N.W
  F := convSub vecTensor M.F N.F
  defined_W := DefinedOver.convSub_vecTensor M.defined_W N.defined_W
  opposed := by
    simp only [conjSub_convSub]
    exact M.opposed.tensor N.opposed isTensorProduct_vecTensor

lemma tens_piece : (M.tens N).piece = convSub vecTensor M.piece N.piece := by
  simp only [piece, tens, conjSub_convSub]
  exact M.opposed.tensor_piece N.opposed isTensorProduct_vecTensor

lemma tens_action (t) : (M.tens N).action t = glTens (M.action t, N.action t) := by
  refine (M.tens N).action_eq fun i x hx => ?_
  rw [tens_piece, ← M.hodgeSpace_eq, ← N.hodgeSpace_eq] at hx
  exact mem_hodgeSpace.mp (convSub_le_hodgeSpace i hx) t

lemma tens_sys : (M.tens N).sys = M.sys.tens N.sys :=
  RSys.ext (map_one glTens).symm (funext (M.tens_action N))

end MHS

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {X : RSys K I n} {Y : RSys K I m} {h : HT → I}


lemma dRSub_vecTensor (X : RSys K I n) (Y : RSys K I m) :
    (X.tens Y).dRSub (Submodule.map₂ vecTensor S T) =
      Submodule.map₂ vecTensor (X.dRSub S) (Y.dRSub T) :=
  map_vecTensor _ _

lemma dRSub_convSub (X : RSys K I n) (Y : RSys K I m) (k) :
    (X.tens Y).dRSub (convSub vecTensor A B k) =
      convSub vecTensor (fun i => X.dRSub (A i)) (fun j => Y.dRSub (B j)) k :=
  map_convSub (fun _ _ => kronecker_mulVec_vecTensor ..) _ _ _

lemma IsSub.tens (hs : X.IsSub S) (ht : Y.IsSub T) :
    (X.tens Y).IsSub (Submodule.map₂ vecTensor S T) where
  defined := hs.defined.map₂_vecTensor ht.defined
  defined_dR := by
    rw [dRSub_vecTensor]
    exact hs.defined_dR.map₂_vecTensor ht.defined_dR
  stable i := (hs.stable i).tens (ht.stable i)

lemma IsSub.convSub_tens (ha : ∀ i, X.IsSub (A i)) (hb : ∀ j, Y.IsSub (B j)) (k) :
    (X.tens Y).IsSub (convSub vecTensor A B k) :=
  IsSub.iSup fun i => IsSub.iSup fun j => IsSub.iSup fun _ => (ha i).tens (hb j)

lemma HasMHS.tens {M N} (hx : X.HasMHS h M) (hy : Y.HasMHS h N) :
    (X.tens Y).HasMHS h (M.tens N) where
  act t := by rw [MHS.tens_action, tens_T, hx.act, hy.act]
  defined p := by
    rw [MHS.tens_F, dRSub_convSub]
    exact DefinedOver.convSub_vecTensor hx.defined hy.defined p


lemma IsMHS.tens (hx : X.IsMHS h) (hy : Y.IsMHS h) : (X.tens Y).IsMHS h :=
  (hx.hasMHS.tens hy.hasMHS).isMHS

lemma vecTensor_mem_hodgePiece {x y i j}
    (hx : x ∈ X.hodgePiece h i) (hy : y ∈ Y.hodgePiece h j) :
    vecTensor x y ∈ (X.tens Y).hodgePiece h (i+j) :=
  vecTensor_mem_hodgeSpace hx hy

lemma W_part (X : RSys K I n) (h : HT → I) :
    X.W h = fun w => part (X.hodgePiece h) (fun i => i.1 + i.2 ≤ w) := rfl

lemma F_part (X : RSys K I n) (h : HT → I) :
    X.F h = fun p => part (X.hodgePiece h) (fun i => p ≤ i.1) := rfl


namespace Exhausts

variable (hx : X.Exhausts h) (hy : Y.Exhausts h)
include hx hy

lemma tens : (X.tens Y).Exhausts h :=
  hx.tensor hy

lemma tens_hodgePiece :
    (X.tens Y).hodgePiece h = convSub vecTensor (X.hodgePiece h) (Y.hodgePiece h) :=
  hx.tensor_space hy

lemma tens_W (w) :
    (X.tens Y).W h w = convSub vecTensor (X.W h) (Y.W h) w := by
  simp only [W_part, hx.tens_hodgePiece hy]
  symm
  have e := convSub_part_le vecTensor (X.hodgePiece h) (Y.hodgePiece h)
    (fun i => i.1 + i.2) (fun _ _ => add_add_add_comm ..) w
  exact e

lemma tens_F (p) :
    (X.tens Y).F h p = convSub vecTensor (X.F h) (Y.F h) p := by
  simp only [F_part, hx.tens_hodgePiece hy]
  symm
  have e := convSub_part_ge vecTensor (X.hodgePiece h) (Y.hodgePiece h)
    Prod.fst (fun _ _ => rfl) p
  exact e

lemma tens_FdR (p) :
    (X.tens Y).FdR h p = convSub vecTensor (X.FdR h) (Y.FdR h) p := by
  rw [FdR, hx.tens_F hy, dRSub_convSub]
  rfl

end Exhausts
end RSys
end OAI.NumberTheory.Transcendence.Groups
