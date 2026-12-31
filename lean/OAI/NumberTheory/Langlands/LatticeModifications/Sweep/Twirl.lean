module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pipe
public import OAI.NumberTheory.Langlands.DG.SwapDiag
import OAI.NumberTheory.Langlands.Probe.Swap

/-!
# Swapping the two probe axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable {A B C : DGCat.{0}}

def mapTapIso {d : ℕ} (f : A ⟶ axle d B) (x : ℚ)
    (g : A ⟶ B) (eq : f ≫ (dialTap d B x).arr = g) :
    f.h ⋙ tap d B x ≅ g.h :=
  Functor.isoWhiskerLeft _ (dialTap d B x).hArr.symm ≪≫
    (DMap.hComp _ _).symm ≪≫ eqToIso (congrArg DMap.h eq)

abbrev twirl (d : ℕ) (C : DGCat.{0}) :
    axle d (axle d C) ⟶ axle d (axle d C) :=
  (swapDiag (axleK d) (axleK d) C).arr

lemma twirl_tap (d : ℕ) (C : DGCat.{0}) (y : ℚ) :
    twirl d C ≫ (dialTap d (axle d C) y).arr = pipe d (dialTap d C y).arr := by
  unfold twirl dialTap pipe
  rw [← Strict.arr_comp, vert_swap, DMap.diag_arr]

def twirlCells (d : ℕ) (x y : ℚ) (W : (axle d (axle d C)).Obj) :
    (tap d C y).obj ((tap d (axle d C) x).obj W) ≅
      (tap d C x).obj ((tap d (axle d C) y).obj ((twirl d C).obj W)) := by
  refine Iso.symm ?_
  exact (tap d C x).mapIso ((mapTapIso _ _ _ (twirl_tap d C y)).app W) ≪≫
    objPipeTap d (dialTap d C y).arr x W ≪≫ (dialTap d C y).hArr.app _


variable [Stable C]

abbrev Drum.echo [PricingAPI] (D : Drum C) (d : ℕ) (z w : ℍ) : Price (axle d (axle d C)).triCat :=
  (D.loop d w).sound d z

lemma display_twirl [PricingAPI] [ComparisonAPI]
    (D : Drum C) (d : ℕ) (z w : ℍ) :
    (D.echo d z w).Display (D.echo d w z) (twirl d C).h := by
  have m := (priced (one d) C).stack_model (priced (one d) (axle d C)) ⟨_, D.full⟩
  have v := m.toView.display (m.reframe (swapBlocks (one d) (one d)).reframe)
    (twirl d C).h ⟨(twirl d C).rep,⟨Iso.refl _⟩⟩
    (fun t W => Tuned.of_iso ⟨twirlCells d (t (.inl ())) (t (.inr ())) W⟩)
    (upper_pair (here_mem z) (here_mem w))
  exact v

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
