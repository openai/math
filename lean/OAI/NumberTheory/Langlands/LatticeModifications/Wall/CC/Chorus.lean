module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trade
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy.WavyAction

/-!
# Doubled curvature tests
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open Sampling Berk Duo
variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
variable {C : Scene S F}

private def both (x y : C.Path A) : C.duo.Path A where
  tune
    | (false,i) => x.tune i
    | (true,i) => y.tune i
  strings z := twice (x.strings z) (y.strings z)
  match_strings z := by
    rintro ⟨(_|_),i⟩
    · exact x.match_strings z i
    · exact y.match_strings z i

private lemma harbor {x y : C.Path A} {b N}
    (hx : x.Harbor b N) (hy : y.Harbor b N) : (both x y).Harbor b N := by
  refine ⟨hx.nonneg,?_,?_,?_⟩
  · rintro ⟨⟨(_|_),i⟩,j⟩
    · exact hx.balanced ⟨i,j⟩
    · exact hy.balanced ⟨i,j⟩
  · rintro ⟨⟨(_|_),i⟩,j⟩
    · exact hx.pole ⟨i,j⟩
    · exact hy.pole ⟨i,j⟩
  · rintro ⟨(_|_),i⟩
    · exact hx.dock i
    · exact hy.dock i

private def port : S.Panel ⊕ S.Panel ≃ S.duo.Panel where
  toFun
    | .inl i => ⟨(false,i.1),i.2⟩
    | .inr i => ⟨(true,i.1),i.2⟩
  invFun
    | ⟨(false,i),j⟩ => .inl ⟨i,j⟩
    | ⟨(true,i),j⟩ => .inr ⟨i,j⟩
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨⟨(_|_),i⟩,_⟩ <;> rfl

private lemma current {x y : C.Path A} (h : y.voltage = x.voltage)
    (w : S.duo.Panel → ℝ) :
    (both x y).current w = x.current (sumWave w) := by
  funext z
  erw [Path.current,← port.sum_comp,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w _ * x.voltage i z + w _ * y.voltage i z = _
  rw [h,← add_mul]; rfl

variable {f : Fan S} {e : Season f F}
variable {w : S.duo.Panel → ℝ} {u : e.Pair → EReal} {b : ℝ}
variable (h : e.C.duo.Wavy b w u)
include h

lemma chorus (ha : IsCurve A)
    {x y : e.C.Path A} {N} (hx : x.Harbor b N) (hy : y.Harbor b N)
    (hv : y.voltage = x.voltage) (i : R.JAll) (m : ℝ) :
    WPSHOn (inner F.K A) fun z =>
      -clip m (u (i • twice (x.strings z) (y.strings z)) - ↑(x.current (sumWave w) z)) := by
  rw [← current hv]
  exact (h.rotate (R.duoDiagonal i)).curve ha (harbor hx hy) m

lemma stage_flat (hb : 0 ≤ b) (ha : IsCurve A)
    {g} (hg : (stage e).allows g) (i : R.JAll) (m : ℝ) :
    WPSHOn (inner F.K A) fun z => -clip m (u (i • g z)) := by
  obtain ⟨a,p⟩ := hg
  simp only [p]
  exact (h.rotate _).flat_curve hb ha a m
