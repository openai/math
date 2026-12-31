module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pipe
public import OAI.NumberTheory.Langlands.DG.SwapDiag
import OAI.NumberTheory.Langlands.Probe.Swap

/-!
# Spinning the two probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable {C : DGCat.{0}}

private lemma at_swap (K : Shape) (i j : K.Obj) (v : (K ⤇ K ⤇ C).Obj) :
    (vert C j).obj ((vert (K ⤇ C) i).obj v) =
      (vert C i).obj ((vert (K ⤇ C) j).obj ((swapDiag K K C).obj v)) := by
  have h := congrArg (fun F => F.obj v) (vert_swap K K C j)
  exact (congrArg ((vert C i).obj) h).symm

variable [PricingAPI] [ComparisonAPI] [Stable C]

lemma Drum.spin (R : Drum C) (d : ℕ) (z w : ℍ) :
    ((R.loop d w).sound d z).Display ((R.loop d z).sound d w)
      (swapDiag (axleK d) (axleK d) C).h := by
  have m := (priced (one d) C).stack_model (priced (one d) _) ⟨_,R.full⟩
  let f := swapDiag (axleK d) (axleK d) C
  refine m.toView.display (m.reframe (swapBlocks (one d) (one d)).reframe)
    f.h ⟨f.enh,⟨eqToIso f.enh_h⟩⟩ ?_ (upper_pair (here_mem z) (here_mem w))
  intro x X
  let i := Probe.corner (one d) (x ∘ Sum.inl)
  let j := Probe.corner (one d) (x ∘ Sum.inr)
  exact .of_iso ⟨eqToIso (at_swap (axleK d) i j X)⟩


omit [PricingAPI] [ComparisonAPI] [Stable C] in
def pipe_swap {D : DGCat.{0}} {L : Shape} (F : D ⟶ L ⤇ C)
    (d : ℕ) (y : L.Obj) (w : (axle d D).Obj) :
    (pipe d (F ≫ (vert C y).arr)).obj w ≅
    (vert _ y).obj ((swapDiag (axleK d) L C).obj ((pipe d F).obj w)) := by
  refine objPipeComp .. ≪≫ ?_
  rw [pipe,DMap.diag_arr]
  refine ((Strict.hArr _).app _) ≪≫ ?_
  have e := congrArg (fun H => H.obj ((pipe d F).obj w)) (vert_swap (axleK d) L C y)
  exact eqToIso e.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
