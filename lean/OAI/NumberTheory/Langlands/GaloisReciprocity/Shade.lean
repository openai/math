module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Fold
public import OAI.NumberTheory.Langlands.CellFrame.FramePoint
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.BlochKato.Trim
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace
import OAI.NumberTheory.Langlands.BinStep
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Framing a thermal clip
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Pressure _root_.MeasureTheory ProbabilityTheory

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Finite framing. -/
structure Shade (L : Type) [CompleteLattice L] where
  I : Type
  [finite : Fintype I]
  frame : CellFrame L I
  y : I → ℝ

attribute [instance] Shade.finite

namespace Shade

def point (s : Shade L) := s.frame.point s.y

/-- Frames the monotone image. -/
structure Images (s : Shade L) (x : Score2 L) (f : ℝ → ℝ) (R : ℝ) : Prop where
  odd (t) : f (-t) = -f t
  mono : Monotone f
  bound (j) : |s.y j| ≤ R
  point : s.point.toScore = x.map f mono

open BlochKato

variable {x : Score2 L} {f : ℝ → ℝ} {R η : ℝ}

lemma exists_images
    (fr : ∀ y, Trim x y → ∃ (ι : Type) (_ : Fintype ι) (A : CellFrame L ι), ∃ g, A.point g = y)
    (hf : Clip f R η) (hfin : (Set.range f).Finite) :
    ∃ s : Shade L, s.Images x f R := by
  have hs := x.finiteStep_map hf.mono hfin
  let y : Score2 L := ⟨_,hs.bounded.l2⟩
  obtain ⟨ι,_,A,g,hg⟩ := fr y ⟨hs,f,hf.mono,rfl⟩
  have hy : y.InRange (-R) R := ((x.realizes.map _ hf.mono).inRange_iff ..).mpr
    (.of_forall fun u => abs_le.mp (hf.le u))
  refine ⟨⟨ι,A,(g ⊔ fun _ => -R) ⊓ fun _ => R⟩,hf.odd,hf.mono,fun j => ?_,?_⟩
  · exact abs_le.mpr ⟨le_inf le_sup_right
      ((abs_le.mp (hf.le 0)).1.trans (abs_le.mp (hf.le 0)).2), inf_le_right⟩
  · simp only [point,A.point_inf,A.point_sup,A.point_const,hg]
    change (y.toScore ⊔ Score.constant (-R)) ⊓ Score.constant R = _
    rw [sup_eq_left.mpr hy.1,inf_eq_left.mpr hy.2]

def blind (s : Shade L) : Shade L := { s with y := 0 }

@[simp] lemma point_blind (s : Shade L) : s.blind.point = 0 := s.frame.point_zero

lemma images_blind (s : Shade L) (x : Score2 L) {R : ℝ} (hR : 0 ≤ R) :
    s.blind.Images x 0 R := by
  refine ⟨by simp,monotone_const,fun _ => (abs_zero (α:=ℝ)).symm ▸ hR,?_⟩
  rw [point_blind]
  exact ((x.grid.realizes_zero.eq_iff (x.realizes.map _ monotone_const))).mpr
    (Filter.EventuallyEq.refl _ _)

namespace Images

variable {s : Shade L}

lemma dist (h : s.Images x f R) :
    dist s.point x = Real.sqrt (∫ t, (f t - t)^2 ∂x.law) := by
  change s.point.d2 x.toScore = _
  rw [h.point,(x.realizes.map _ h.mono).d2 x.realizes, x.law_grid]

lemma mean (h : s.Images x f R) (hx : x.law = gaussianReal 0 1) :
    s.point.mean = 0 := by
  have neg : x.law.map Neg.neg = x.law := by rw [hx,gaussianReal_map_neg,neg_zero]
  rw [h.point,(x.realizes.map _ h.mono).mean,x.law_grid]
  have e : (∫ t, f t ∂x.law) = -∫ t, f t ∂x.law := calc
    _ = ∫ t, f t ∂(x.law.map Neg.neg) := by rw [neg]
    _ = _ := by
      rw [integral_map measurable_neg.aemeasurable h.mono.measurable.aestronglyMeasurable]
      simp only [h.odd,integral_neg]
  linarith

end Images
end Shade
end OAI.NumberTheory.Langlands.GaloisReciprocity
