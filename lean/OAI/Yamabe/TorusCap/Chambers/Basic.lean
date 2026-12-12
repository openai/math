module

public import OAI.Yamabe.Monopole.TorusWeights

/-!
Linear forms for the roots and weights in the lifted alcove of torus angles.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

def alcove : Set TorusAngles :=
  {t | (∀ i : Fin 3, t i.castSucc ∈ Set.Icc 0 (1 / 2)) ∧ t 3 ∈ Set.Icc (-1) 1}

def strictAlcove : Set TorusAngles :=
  {t | (∀ i : Fin 3, t i.castSucc ∈ Set.Ioo 0 (1 / 2)) ∧ t 3 ∈ Set.Ioo (-1) 1}

abbrev Floors := Weight → ℤ

def openCell (f : Floors) : Set TorusAngles :=
  {t | t ∈ strictAlcove ∧ ∀ w : Weight, w.eval t ∈ Set.Ioo (f w : ℝ) ((f w : ℝ) + 1)}

/-- A chamber is specified by the floors of all matter weights, attained
simultaneously and strictly (hence not on any weight wall). -/
structure Chamber where
  floor : Floors
  inhabited_cell : (openCell floor).Nonempty

/-- The closed polytope: used for all incidences. -/
def Chamber.cell (c : Chamber) : Set TorusAngles :=
  {t | t ∈ alcove ∧ ∀ w : Weight, w.eval t ∈ Set.Icc (c.floor w : ℝ) ((c.floor w : ℝ) + 1)}

/-- At `t ∈ c.cell`, these are the resonant weights (integral evaluation at `t`)
on the increasing side (evaluation strictly larger in the open cell). -/
def Chamber.plus (c : Chamber) (t : TorusAngles) : Finset Weight :=
  Finset.univ.filter (fun w => w.eval t = (c.floor w : ℝ))

/-- Sign of the resonant root positive on displacement into the open alcove.
For axes with `2tᵢ` integral in the alcove: true at `tᵢ = 0` selects root +2,
false at `tᵢ = 1/2` selects root −2. -/
def upper (t : TorusAngles) (i : Fin 3) : Bool := decide (t i.castSucc = 0)

/-- Twelfths grid: for the old labels and wall comparison points of our arithmetic
protocol. Not imposed for transport *within* a closed chamber. -/
def grid : Set TorusAngles :=
  {t | t ∈ alcove ∧ ∀ i, ∃ n : ℤ, 12 * t i = n}

theorem eval_expand (w : Weight) (t : TorusAngles) :
    w.eval t = w.coeff 0 * t 0 + w.coeff 1 * t 1 + w.coeff 2 * t 2 + w.coeff 3 * t 3 := by
  simp [Weight.eval, TorusAngles.pairing, Fin.sum_univ_four]

end Yamabe.TorusCap.Chambers

end

end

end OAI
