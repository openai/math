module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
import OAI.NumberTheory.Langlands.LatticeModifications.LensLimits

/-!
# Socket: connecting a projector to a flash
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Filter

variable {K : Ac.{0}} [Tensor K] {I J : Type}

/-- Uniform normalization: each eye has unit length scale. -/
def Lot.Even (x : Lot K I) : Prop := ∀ i, (x.rod i).eye.scale = 1

def cutoff (C D : Ac) : AF C D where
  obj _ := 0
  map _ := 0
  map_aid _ := (Mor.aid_zero D).symm
  map_seq _ _ := by simp
  map_add _ _ := by simp

namespace Projector
variable [Serre.Available.{0}] {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable (P : Projector x y b)

structure Plugged : Prop where
  whole : P.scope.Whole
  one : ∀ᶠ i in x.U.f, ∀ h, (P.scope.foot i h).lens.r = 1

theorem plugged_of_even (h : P.scope.Whole) (hx : x.Even) (hy : y.Even) :
    P.Plugged := by
  refine ⟨h, Eventually.of_forall fun i hi => ?_⟩
  have u := (P.scope.foot i hi).lens.tendsto_scale
  rw [hx,mul_one] at u
  simp only [hy _] at u
  exact tendsto_nhds_unique u tendsto_const_nhds

variable {P}

open Classical in
def Plugged.flash (h : P.Plugged) : Flash x.H b y.H where
  E i := if hi : P.scope.good i then (P.scope.foot i hi).lens.E else cutoff _ _
  ae := by
    filter_upwards [h.whole,h.one] with i hi he
    rw [dite_eq_left hi, ← he hi]
    exact (P.scope.foot i hi).lens.scales

theorem Plugged.flash_eq (h : P.Plugged) (i : I) (hi : P.scope.good i) :
    h.flash.E i = (P.scope.foot i hi).lens.E := dite_eq_left hi

end Projector
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
