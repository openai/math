module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Palette
public import OAI.NumberTheory.Langlands.FPi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Recipe data for an ASC palette
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

abbrev Knob (Y : Type) (Q : ℕ) := (Y → ZMod Q) ≃+ (Y → ZMod Q)

/-- Marker action data on label space G. The `M g` should
arise from a Galois representation mod Q. -/
structure Dial (G : Type) where
  Y : Type
  [finite_Y : Finite Y]
  Q : ℕ
  [neZero_Q : NeZero Q]
  M (g : G) : Knob Y Q

/-- Ingredients for wound tags besides the marker action.

* Hidden word v, encoded as vector b(v), carrying
  a stored message for each station.
* `mix` measures some linear statistics.
* `L` gives a noise width.
* `theta` gives base temperature.
-/
structure Mixing (Y : Type) (Q : ℕ) (I : Type) where
  V : Alphabet
  b : V → (Y → ZMod Q)
  d : I → ℕ
  L : I → ℕ
  [neZero_L (i : I) : NeZero (L i)]
  msg (i : I) : V → Fin (d i) → ZMod Q
  mix (i : I) : (Y → ZMod Q) →+ (Fin (d i) → ZMod Q)
  theta : ℝ

attribute [instance] Dial.finite_Y Dial.neZero_Q Mixing.neZero_L

/-- Ingredients for wound tags on a system of labels G, probes I. -/
structure Recipe (G I : Type) extends Dial G, Mixing Y Q I

abbrev Mixing.make {Y G I : Type} [Finite Y] {Q : ℕ} [NeZero Q]
    (w : Mixing Y Q I) (M : G → Knob Y Q) : Recipe G I where
  Y := Y
  Q := Q
  M := M
  toMixing := w

namespace Recipe

variable {G I : Type} (R : Recipe G I)

abbrev Hot : Alphabet := .ofFinite (R.Y → ZMod R.Q)
abbrev Phase (i : I) : Alphabet := .ofFinite (Fin (R.d i) → ZMod R.Q)
abbrev Noise (i : I) : Alphabet := .ofFinite (Fin (R.d i) → Fin (R.L i))
abbrev Cell (i : I) : Alphabet := (R.Phase i).prod (R.Noise i)

def embedNoise (i : I) (n : R.Noise i) : R.Phase i :=
  fun j => ((n j).val : ZMod R.Q)

abbrev stock [Finite I] : Stock where
  Hot := R.Hot
  Rest := R.Hot.prod R.V
  Fresh := Lab.fpi R.Cell

end Recipe
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

variable (ι : Type) (Q : ℕ)

def eye [DecidableEq ι] (j : ι × ι) : ZMod Q :=
  if j.1 = j.2 then 1 else 0

variable {ι Q} [Fintype ι]

def diagSum (x : ι × ι → ZMod Q) : ZMod Q :=
  ∑ i, x (i, i)

/-- Extract the trace by applying the action difference to the identity. -/
def pulse [DecidableEq ι] (m n : Knob (ι × ι) Q) : ZMod Q :=
  diagSum (n (m.symm (eye ι Q)))

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
