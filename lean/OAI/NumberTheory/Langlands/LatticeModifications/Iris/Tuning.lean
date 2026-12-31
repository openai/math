module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Instruments
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Civil

/-!
# Full instruments at clear windows

A clear civil window prices all gear cuts. In a lit aperture run
with growing fiscal width it brings all the economic instruments
for the visibility argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Lander Mirror Filter Supply Costume
open scoped Ac

lemma on_of_clear {a : Armor} {w : Window a} (civil : w.Civil) (clear : w.Clear)
    (e : ℝ) : (w.locker e).gear.On :=
  let s := civil.stock e
  { ranks := s.ranks
    rotors := s.ready.rotors
    floats := s.ready.floats
    covers A := by
      obtain ⟨F,P,r,p,-,h⟩ := s.ready.covers (clear e A)
      exact ⟨F,P,s.ready.floats r,p,h⟩ }

variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Theme I}

lemma tuned (ci : U.CI) (R : Run E T) (m : T.Records)
    {W} (p : 0 < W) (w : ∀ i, R.d i = W)
    (deep : Tendsto R.e U.f atTop)
    (civil : ∀ i, (R.win i).Civil)
    (clear : ∀ i, (R.win i).Clear) :
    Instruments U (R.holder m) W := by
  have y (i) (le : W ≤ R.e i) :=
    (civil i).civil (show 0 < R.d i by rw [w]; exact p) ((w i).trans_le le)
  have width (i) (le : W ≤ R.e i) : (R.holder m i).width = W :=
    (y i le).width.trans (w i)
  let j := desk U (R.holder m) W
  have scale (i) (le : W ≤ R.e i) : j.scale i = 1 :=
    (div_eq_one_iff_eq p.ne').mpr (width i le)
  have late := deep.eventually (eventually_ge_atTop W)
  refine ⟨p, ?_, ci, fun i => on_of_clear (civil i) (clear i) (R.e i), ?_, ?_⟩
  · filter_upwards [late] with i le
    refine ⟨(y i le).valid, fun A => clear i _ A, ?_⟩
    have : (R.holder m i).width = R.d i := (y i le).width
    rw [this]
    exact (y i le).tau
  · exact late.mono fun i le => (scale i le).symm ▸ one_pos
  · intro C
    filter_upwards [late,deep.eventually (eventually_ge_atTop C)] with i le h
    change j.scale i * C ≤ _
    rw [scale i le, one_mul]
    exact h.trans_eq ((civil i).width (p.trans_le le)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
