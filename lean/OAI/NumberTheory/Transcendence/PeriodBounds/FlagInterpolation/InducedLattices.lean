module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.SubspaceAdaptation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.SmallHeight

/-!
# Low-height adapted bases and induced lattices

 *Arithmetic estimates* L2b and L4d, *p-adic Schanuel* §9.1.
See ArithmeticOrbits.Quiet. Here all families are along the ultrafilter.

* `Bobbin`: low-height weight-adapted coordinates on the subspace itself;
arbitrary, not requiring saturation.
* `Shuttle`: weight-adapted coordinates on the quotient lattice with
low-height integral lifts of basis vectors.
* `InducedLatticeBounds`: existence, including for the saturated intersection lattice;
  and simultaneous weight and chain adaptation over ℚ (not necessarily
  with saturation).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix

open ArithmeticOrbits

variable {Ω I J : Type} {u : Ultrafilter Ω} (K : LogScale u)

abbrev asRat (A : Matrix I J ℤ) : Matrix I J ℚ := A.map (Int.castRingHom ℚ)

variable (w : I → ℤ) (V : Ω → Submodule ℚ (I → ℚ)) (v : J → ℤ)

structure Bobbin [Fintype J] (M : Ω → Matrix I J ℤ) : Prop where
  range : ∀ᶠ ω in u, LinearMap.range (asRat (M ω)).mulVecLin = V ω
  wt : ∀ᶠ ω in u, pull (asRat (M ω)) (std (-w)) = std (-v)
  small : SubpowerNormMatrix u K.height M

structure Shuttle [Fintype I] [DecidableEq J] (P : Ω → Matrix J I ℤ) : Prop where
  ker : ∀ᶠ ω in u, LinearMap.ker (asRat (P ω)).mulVecLin = V ω
  wt : ∀ᶠ ω in u, push (asRat (P ω)) (std (-w)) = std (-v)
  lifts : ∃ Q : Ω → Matrix I J ℤ, SubpowerNormMatrix u K.height Q ∧ ∀ᶠ ω in u, P ω * Q ω = 1

def HasRetraction [Fintype I] [DecidableEq J] (M : Ω → Matrix I J ℤ) : Prop :=
  ∃ S : Ω → Matrix J I ℤ, SubpowerNormMatrix u K.height S ∧ ∀ᶠ ω in u, S ω * M ω = 1

structure InducedLatticeBounds : Prop where
  cutIn {I : Type} [Fintype I]
    {V : Ω → Submodule ℚ (I → ℚ)} (hv : SubpowerHeightSpace u K.height V) (w : I → ℤ) :
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (v : J → ℤ) (M : Ω → Matrix I J ℤ),
        Bobbin K w V v M ∧ HasRetraction K M
  cutOut {I : Type} [Fintype I]
    {V : Ω → Submodule ℚ (I → ℚ)} (hv : SubpowerHeightSpace u K.height V) (w : I → ℤ) :
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (v : J → ℤ) (P : Ω → Matrix J I ℤ),
        Shuttle K w V v P
  smallOut {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {V : Ω → Submodule ℚ (I → ℚ)} {w : I → ℤ} {v : J → ℤ} {P : Ω → Matrix J I ℤ}
    (hv : SubpowerHeightSpace u K.height V) (h : Shuttle K w V v P) :
      SubpowerNormMatrix u K.height P
  cheapIn {I J : Type} [Fintype I] [Fintype J]
    {V : Ω → Submodule ℚ (I → ℚ)} (hv : SubpowerHeightSpace u K.height V)
    {M : Ω → Matrix I J ℤ} (hm : SubpowerNormMatrix u K.height M) :
      SubpowerHeightSpace u K.height (fun ω => (V ω).comap (asRat (M ω)).mulVecLin)
  cheapOut {I J : Type} [Fintype I] [Fintype J]
    {V : Ω → Submodule ℚ (I → ℚ)} (hv : SubpowerHeightSpace u K.height V)
    {P : Ω → Matrix J I ℤ} (hp : SubpowerNormMatrix u K.height P) :
      SubpowerHeightSpace u K.height (fun ω => (V ω).map (asRat (P ω)).mulVecLin)
  chain {I J : Type} [Fintype I] [DecidableEq I] [Finite J]
    {V : J → Ω → Submodule ℚ (I → ℚ)} (hv : ∀ j, SubpowerHeightSpace u K.height (V j))
    (hc : ∀ᶠ ω in u, ∀ i j, V i ω ≤ V j ω ∨ V j ω ≤ V i ω) (w : I → ℤ) :
      ∃ A : Ω → Matrix I I ℤ, SubpowerNormMatrix u K.height A ∧
        SubpowerHeightMatrix u K.height (fun ω => (asRat (A ω))⁻¹) ∧
        Quiet u K.height (fun ω => (A ω).det) ∧
        ∀ᶠ ω in u, Shows (std (-w)) (-w) (asRat (A ω)) ∧
          (A ω).det ≠ 0 ∧ ∀ j, Views (asRat (A ω)) (V j ω)
  solve {I J L : Type} [Fintype I] [Fintype J]
    {A : Ω → Matrix I J ℚ} (ha : SubpowerHeightMatrix u K.height A)
    {D : Ω → Matrix I L ℚ} (hd : SubpowerHeightMatrix u K.height D)
    (he : ∀ᶠ ω in u, ∃ B : Matrix J L ℚ, A ω * B = D ω) :
      ∃ B : Ω → Matrix J L ℚ, SubpowerHeightMatrix u K.height B ∧ ∀ᶠ ω in u, A ω * B ω = D ω
  det {I : Type} [Fintype I] [DecidableEq I]
    {A : Ω → Matrix I I ℚ} (ha : SubpowerHeightMatrix u K.height A) :
      Cheap u K.height (fun ω => (A ω).det)
  clear {I J : Type} [Fintype I] [Fintype J] {M : Ω → Matrix I J ℚ} (h : SubpowerHeightMatrix u K.height M) :
    ∃ (d : Ω → ℤ) (N : Ω → Matrix I J ℤ), Quiet u K.height d ∧ SubpowerNormMatrix u K.height N ∧
      (∀ n, 0 < d n) ∧ ∀ n, asRat (N n) = (d n : ℚ) • M n

def InducedLatticeTheorem : Prop :=
  ∀ {Ω : Type} {u : Ultrafilter Ω} (K : LogScale u), InducedLatticeBounds K

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
