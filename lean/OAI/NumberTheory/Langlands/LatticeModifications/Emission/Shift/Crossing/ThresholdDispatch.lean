module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Threshold
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Threshold.ThresholdWalk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivery

/-!
# Threshold and dispatch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Emission
open Supply Travel _root_.CategoryTheory Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {β : TempoBand U} {γ : TempoBand V}
  {A : S.Patch} {B : T.Patch} {c g F : Face} {i j : S.Pad U}

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {D : Depot K}
  {x : Years K S} {y : Years K T}
  {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}

namespace Shift.Crossing

variable {b : U.Branch V} {k : Shift x b y} {r : Face → ℝ}
    (h : k.Crossing β γ p q s A B g F r)
    (t : D.Threshold x β p s A c g F) (u : D.Threshold y γ q s B c g F)
include h t u

lemma minor :
    k.Crossing β γ p q s A B c F r :=
  ⟨t.small, u.small, h.ignited, h.lets⟩

lemma enter [Theme.GrowLaw] [CableKit] (l : D.Law) {j : T.Pad V}
    (hi : OnRamp b β γ A g F i) (hj : B.Fits γ g F j)
    (w : i.tempo.roll b ≤ j.tempo) :
    D.enter U x c g i.data ≫ D.dispatch k B g F i j =
      D.dispatch k B c F i j ≫ D.enter V y c g j.data := by
  have hi' : OnRamp b β γ A c F i := ⟨fits_narrow t.le hi.fits, hi.time⟩
  have a := h.delivers hi hj w
  have z := (h.minor t u).delivers hi' (fits_narrow t.le hj) w
  have o := a.board
  have v := o.fits hi
  have e := l.air.enter (z.air o) (a.air o) (t.gate_fits hi.fits) (u.gate_fits v)
  rw [a.eq l o, z.eq l o, ← Category.assoc, e.w, Category.assoc,
    ← u.walk l.toBasicLaw v hj w, ← Category.assoc]

end Shift.Crossing
end Emission
end OAI.NumberTheory.Langlands.LatticeModifications
