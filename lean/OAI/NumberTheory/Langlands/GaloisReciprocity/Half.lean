module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SurfaceBasic

/-!
# Half-depth test

Inequalities expressing the possible correlation (through depth) of
slot reads on independent factors. Used in P8 packing to check that
flags have small such correlation via transfer through lenses. These
suffice in place of exposing the depth means themselves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky}

namespace Shape

variable (X : Shape K)

def half : Shape K := ⟨X.side, (1 / 2 : NNReal) • X.thick⟩

theorem thick_half (z : K.Z) : X.half.thick z = 1 / 2 * X.thick z := rfl

theorem half_starts : X.half.Starts X :=
  Filter.Eventually.of_forall fun z => by
    rw [thick_half, one_div_mul_eq_div]
    exact half_le_self (X.thick.nonneg_apply z)

end Shape

namespace Surface

variable {S : Static} (F : Surface K S)

/-- Prefix half the depth of the whole slot. -/
def half (X : Shape K) {A} : (F.slot X).Cut A :=
  F.into X.half_starts ⊤

/-- Local occupation fraction. -/
def frac {X : Shape K} {A} (w : (F.slot X).Cut A) (z : K.Z) : ℝ :=
  F.occ w z / X.thick z

open _root_.MeasureTheory

/-- Half-depth law. From the fact that local depth densities are decreasing,
and multiply on independent passive factors (P8 §72.3). -/
structure HalfLaw : Prop where
  half_le {X A} (w : (F.slot X).Cut A) :
    ∀ᵐ z ∂K.κ, F.frac w z ≤ 2 * F.frac (w ⊓ F.half X) z
  correlation {X A B C} {f : Port A C} {g : Port B C} (h : f.Apart g)
      (w : (F.slot X).Cut A) (v : (F.slot X).Cut B) :
    ∀ᵐ z ∂K.κ,
      F.frac ((F.slot X).push f w ⊓ (F.slot X).push g v) z - F.frac w z * F.frac v z ∈
        Set.Icc 0 (2 * F.frac (w ⊓ F.half X) z - F.frac w z)

end Surface
end OAI.NumberTheory.Langlands.GaloisReciprocity
