module

public import OAI.NumberTheory.Langlands.Param.AugArtin
public import OAI.NumberTheory.Langlands.ParamFamily.Twist
public import OAI.NumberTheory.Langlands.ParamFamily.Euler

/-!
# Interface for Euler data of parameter families
-/

public section

open NumberField Filter

namespace OAI.NumberTheory.Langlands.ParamFamily

/-- Basic formal properties. -/
structure EulerLaws {F : Type} [Field F] [NumberField F] (W : FinPlace F → Type)
    [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
    [∀ v, WeilDegree (W v)] [∀ v, UpperRam (W v)] : Prop where
  euler_zero : (0 : ParamFamily F W).euler = 1
  euler_add {P Q : ParamFamily F W} (hp : P.AlmostUnramified) (hq : Q.AlmostUnramified) :
    (P + Q).euler = P.euler * Q.euler
  euler_dual {P : ParamFamily F W} (hu : P.Unitary) :
    P.dual.euler = P.euler.bar
  euler_twist (P : ParamFamily F W) (hq : ∀ v, WeilDegree.q (W v) = v.q) (s : ℂ) :
    (P.twist s).euler = P.euler.translate s
  tempered {P : ParamFamily F W} (hd : P.CompatibleDim) (hu : P.Unitary) :
    P.euler.Tempered
  card_roots_le {P : ParamFamily F W} (hd : P.CompatibleDim) (v) :
    (P.euler.roots v).card ≤ P.dim
  almostUnramified_iff {P : ParamFamily F W} (hd : P.CompatibleDim) :
    P.AlmostUnramified ↔ ∀ᶠ v in cofinite, (P.euler.roots v).card = P.dim
  card_shifts {P : ParamFamily F W} (hd : P.CompatibleDim) :
    P.euler.shifts.card = Module.finrank ℚ F * P.dim
  one_le_conductor (P : ParamFamily F W) : 1 ≤ P.euler.conductor
  finite_support_artin {P : ParamFamily F W} (hp : P.AlmostUnramified) :
    (Function.support (fun v ↦ (P.finite v).artin)).Finite
  finite_support_augArtin {P : ParamFamily F W} (hp : P.AlmostUnramified) :
    (Function.support (fun v ↦ (P.finite v).augArtin v.Comp)).Finite
  hasSum_augArtin {P : ParamFamily F W} (hd : P.CompatibleDim) (hp : P.AlmostUnramified) :
    HasSum (fun v ↦ (P.finite v).augArtin v.Comp) P.logConductor
  conductor_eq {P : ParamFamily F W} (hp : P.AlmostUnramified) :
    P.euler.conductor = |(discr F : ℝ)| ^ P.dim *
      ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ (P.finite v).artin

class EulerTheory : Prop where
  eulerLaws {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type}
      [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
      [∀ v, WeilDegree (W v)] [∀ v, UpperRam (W v)] :
    EulerLaws W

export EulerTheory (eulerLaws)

end OAI.NumberTheory.Langlands.ParamFamily
