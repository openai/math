module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Well
public import OAI.NumberTheory.Langlands.Rack.NatTransfer
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.Study.LineFacts
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Inks from joint marks

Use positive signed words for the ink spaces, on a study of the
coordinate. For teeth we first have negative signing; fixed displacement
ensures constant meet rank, so we can re-sign positively.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open Geometry.Langlands Probability.Langlands

open BLine ArithmeticIntersections Jensen

variable [Rack.NatTransferWorks.{0,0}]

section
variable [LMS.RevalueAPI.{0}]
variable {p : Nat.Primes} {B : Base} {S : Study (Ground p)}
         {m : Marking B} {e : (B.prime p).Eval} {A : Row B.R.B}

private abbrev inks (S : Study (Ground p)) (m : Marking B)
    (e : (B.prime p).Eval) (A) : RowInk e A :=
  fun U f => SignedOn e.system U (m p e S U) .pos (fun z => (f z).val)

private lemma drip (j : ∀ ⦃U⦄, IsOpen U → On e.system U (m p e S U)) :
    Drip S m (inks S m e A) where
  const _ _ := SignedOn.const _
  shift a _ hf := SignedOn.shift hf (harmOn_const a)
  sup _ hf hg := SignedOn.sup hf hg
  rank hU hf := (SignedOn.rank hf hU (j hU)).const_mul A.dim_pos.le
  shift_input hU hf hh := (((j hU).markOn hf).shift hh).signed _
  tooth {U f} q hU hf hd h := by
    obtain ⟨μ,hμ⟩ := hd
    have hn := (((j hU).markOn hf).signed .neg).shift (harmOn_const h)
    refine (((SignedOn.const q).inf hn).markOn ?_).signed _
    refine (harmOn_const (rk q - callPayoff (μ.map Neg.neg) h)).congr fun x hx => ?_
    filter_upwards [x.tendsto_pt_cn (hU.mem_nhds hx)] with z hz
    rw [←hμ z hz,map_neg_displacement,callPayoff_displacement,gap,sub_sub_cancel]

end

theorem well : WellAPI where
  partner {_} {p _ m} hm e A D := by
    let S := Study.line (Ground p)
    have h : Course S :=
      ⟨⟨(Study.lineFacts _).admissible,isOpen_univ,Set.Subset.rfl⟩,Study.line_regOn_id⟩
    have j : ∀ ⦃U⦄, IsOpen U → On e.system U (m p e S U) :=
      fun U hU => hm e (h.domain.mono hU (Set.subset_univ _))
    refine ⟨_,_,⟨?_,?_⟩,⟨S,h,drip j⟩,⟨S,h,drip j⟩⟩
    · exact fun _ _ => SignedOn.const _
    intro U f g r z hU hf hg hr
    simp only [Weight.gap_eq_mul]
    exact ((SignedOn.mul hf hg).gap ((SignedOn.const z.val).shift hr)
      hU (j hU)).const_mul (A*D).dim_pos.le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
