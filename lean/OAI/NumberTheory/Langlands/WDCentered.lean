module

public import OAI.NumberTheory.Langlands.WD.String
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Centered strings

Here we work over the complex numbers. Centering does not impose a purity condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

variable (W) in
/-- q^z as a complex unit. -/
def WeilDegree.qCpow (z : ℂ) : ℂˣ :=
  Units.mk0 ((q W : ℂ) ^ z) (Complex.cpow_ne_zero_iff.mpr (.inl (cast_q_ne_zero W)))

@[simp] theorem WeilDegree.coe_qCpow (z : ℂ) :
    (qCpow W z : ℂ) = (q W : ℂ) ^ z := rfl

namespace FRep

/-- Twist by the z-th power of the norm. -/
@[instance_reducible]
def normTwist (X : FRep ℂ W) (z : ℂ) : FRep ℂ W := X.unram (qCpow W z)

theorem OpenKer.normTwist {X : FRep ℂ W} (h : X.OpenKer) (z : ℂ) :
    (X.normTwist z).OpenKer := h.unram _

end FRep

namespace WD

/-- Twist by the z-th power of the norm. -/
@[instance_reducible]
def twist (D : WD ℂ W) (z : ℂ) : WD ℂ W := D.unram (qCpow W z)

@[simp] theorem r_twist (D : WD ℂ W) (z : ℂ) : (D.twist z).r = D.r.normTwist z := rfl
theorem N_twist (D : WD ℂ W) (z : ℂ) : (D.twist z).N = D.N := rfl

/-- Centered string of length m + 1, with initial representation X twisted
by -m/2. -/
@[instance_reducible]
def centered (X : FRep ℂ W) (h : X.OpenKer) (m : ℕ) : WD ℂ W :=
  string (X.normTwist (-(m : ℂ) / 2)) (h.normTwist _) m

end WD

end OAI.NumberTheory.Langlands
