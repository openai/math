module

public import OAI.NumberTheory.Langlands.ParamFamily.Euler
public import OAI.NumberTheory.Langlands.ParamFamily.Twist
import OAI.NumberTheory.Langlands.Param.FixedParam
import OAI.NumberTheory.Langlands.ParamRestriction

public section

open Filter

namespace OAI.NumberTheory.Langlands.ParamFamily.AlmostUnramified

variable {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type*}
  [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
  [∀ v, WeilDegree (W v)] {P Q : ParamFamily F W}

lemma zero : (0 : ParamFamily F W).AlmostUnramified :=
  Eventually.of_forall fun _ ↦ Param.trivialOn_zero _

lemma one : (1 : ParamFamily F W).AlmostUnramified :=
  Eventually.of_forall fun _ ↦ Param.trivialOn_one _

lemma add_iff : (P + Q).AlmostUnramified ↔ P.AlmostUnramified ∧ Q.AlmostUnramified := by
  simp only [AlmostUnramified, Param.Unramified, finite_add, Param.trivialOn_add,
    eventually_and]

lemma add (hp : P.AlmostUnramified) (hq : Q.AlmostUnramified) : (P + Q).AlmostUnramified :=
  add_iff.mpr ⟨hp,hq⟩

lemma mul (hp : P.AlmostUnramified) (hq : Q.AlmostUnramified) : (P * Q).AlmostUnramified :=
  (Eventually.and hp hq).mono fun _ h ↦ Param.TrivialOn.mul h.1 h.2

lemma dual (hp : P.AlmostUnramified) : P.dual.AlmostUnramified :=
  Eventually.mono hp fun _ ↦ Param.TrivialOn.dual

lemma twist (hp : P.AlmostUnramified) (s : ℂ) : (P.twist s).AlmostUnramified := by
  filter_upwards [hp] with v hv
  rw [finite_twist, Param.twist, Param.Unramified]
  refine Param.TrivialOn.mul ?_ hv
  rw [Param.trivialOn_line]
  intro x hx
  have hz : HasTime.time x = 0 := by
    change HasTime.time x.1 = 0
    have hd : WeilDegree.deg x.1 = 0 := hx.1
    simp [WeilDegree.time_eq, hd]
  simp [hz]

end OAI.NumberTheory.Langlands.ParamFamily.AlmostUnramified
