module

public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.NumberTheory.Langlands.Low.VatCore
public import OAI.NumberTheory.Langlands.Low.Covers
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.Transverse.Balance
import OAI.NumberTheory.Langlands.Low.FreshCover
import OAI.NumberTheory.Langlands.PackOn.AmpResponse

/-! Feed a full passive realization into a Vat. -/

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (F : TFun N (FB C)) {d : ℝ} (hd : 0 < d) {X Y : N}


variable {S : Store.{0}} {B : ChartBook S} (K : PackOn B N)

private noncomputable def align {i j k : B.Chart} (s : B.Split j i k) (X : N) :
    IsoA ((K.bat i ⊗ₒ X) ⊗ₒ K.bat j) (K.bat k ⊗ₒ X) :=
  (tBraid ..).trans (K.prepend s X)

private lemma implant_eq {i j k : B.Chart} (s : B.Split j i k)
    (p : Sb (win d (F (K.bat i ⊗ₒ X)))) :
    implant F K hd s p = mount F hd (align K s X) p := by
  rw [mount, show (align K s X).hom = (tBraid ..).hom ≫ₐ (K.prepend s X).hom from rfl,
    AF.map_seq, Mor.seq_push]
  rfl

public theorem feed [StarTensor C] [WindowTensor C] [Abel C.op]
    (small : K.Small (rank F)) (cofinal : K.Cofinal (rank F))
    (cover : Covers F.toAF (rank F)) (full : F.Full)
    (hs : Transverse.Strong (rank F))
    (ho : Transverse.Strong (fun X : N.op => rank F X.unop)) :
    FromPack F K where
  small := small
  has_rank := hs.all_sizes
  cover X i _ hd p := by
    obtain ⟨W,r,h⟩ := fresh_cover F hd cover full hs p
    obtain ⟨j,k,s,Z,⟨e⟩⟩ := K.exists_split_covers _ cofinal r i
    obtain ⟨f,hf⟩ := h (e.trans (tBraid ..)) (align K s X)
    refine ⟨j,k,s,X,(eval F _).map f,?_⟩
    rw [implant_eq]
    exact hf
  mds_sub X Y i := by
    obtain ⟨W,r,h⟩ := project_sub F hs (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)
    obtain ⟨j,k,s,Z,⟨e⟩⟩ := K.exists_split_covers _ cofinal r i
    obtain ⟨f,hf⟩ := h (small _) (e.trans (tBraid ..)) (align K s X) (align K s Y)
    refine ⟨j,k,s,F.map f,fun d hd p t => ?_⟩
    have hh := hf d hd p t
    rw [(isRank F).tensor, small, one_mul] at hh
    rw [implant_eq]
    exact hh
  mds_quot X Y i := by
    obtain ⟨W,r,h⟩ := project_quot F ho (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)
    obtain ⟨j,k,s,Z,⟨e⟩⟩ := K.exists_split_covers _ cofinal r i
    obtain ⟨f,hf⟩ := h (small _) (e.trans (tBraid ..)) (align K s Y) (align K s X)
    refine ⟨j,k,s,F.map f,fun d hd p t => ?_⟩
    have hh := hf d hd p t
    rw [(isRank F).tensor, small, one_mul] at hh
    rw [implant_eq]
    exact hh

end OAI.NumberTheory.Langlands.Low
