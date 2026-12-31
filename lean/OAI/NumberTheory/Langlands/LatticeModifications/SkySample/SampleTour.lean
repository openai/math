module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tour
public import OAI.NumberTheory.Langlands.Voice
public import OAI.NumberTheory.Langlands.Jensen.Graphed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
public import OAI.NumberTheory.Langlands.Study.StudyLine
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.Cyc.CycloBasic

/-! Raw movers from an arithmetic marking. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SkySample

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Jensen ArithmeticShtukas Cyc

variable [HaveSys]
  {B : Base} [SlopeTensor B.R] {p : Nat.Primes} [(B.prime p).Central]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  (s : SkySample (B.prime p) C) (m : Marking B)

def tour : Tour p C where
  raw S U := graphed s.emb U (m p s.e S U)

theorem valid_tour [GraphedAPI] (line : Study.LineFacts (K p))
    (conv : (FB.system C).Convolution) (hm : m.SoundAt p) (hj : m.JointAt p) :
    (s.tour m).Valid where
  global := ⟨_, ⟨line.admissible,isOpen_punct _, Set.subset_univ _⟩,
    Set.Subset.rfl, Study.line_regOn_id⟩
  on h := GraphedAPI.preserve _ conv h.isOpen (hj s.e h) (hm.tame s.e h)
  anti h k i := graphed_mono _ i (hm.anti s.e h k i)

end OAI.NumberTheory.Langlands.LatticeModifications.SkySample
