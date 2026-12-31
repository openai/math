module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.RealPole
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Rates

import OAI.NumberTheory.Langlands.Param.Rigidity
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-! P6 ex:order calculation, by bilinear induction. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Extensions

open scoped ComplexConjugate
open HasTime Param

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K]
  {P Q : Param (ZF K ι)} (h : Poles K ι)

include h

private lemma param_pole (hp : P.Unitary) : RealPole P.roots 0 (homDim 1 P) := by
  obtain ⟨x,rfl⟩ := P.unitary_iff_exists.mp hp
  rw [← URep.Class.toParam_one, URep.Class.homDim_toParam, URep.Class.roots_toParam]
  exact RealPole.of_unitary x h

private lemma pure_pole (a b : ℝ) (hp : P.Unitary) (hq : Q.Unitary) :
    RealPole (fun z ↦ ((P.twist a).roots z).tensor (((Q.twist b).roots z).map conj))
      (a + b) (P.homDim Q) := by
  rw [homDim_comm, hq.homDim_eq hp, mul_comm]
  convert (param_pole h (hp.mul hq.dual)).shift (a+b) using 1
  funext z
  rw [roots_mul, roots_dual_eq, hq.roots_inv, roots_twist, roots_twist]
  simp only [Multiset.tensor, Multiset.map_bind, Multiset.bind_map,
    Multiset.map_map, Function.comp_def, Complex.ofReal_add, add_mul, Complex.exp_add,
    map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  simp_rw [mul_mul_mul_comm (Complex.exp ((a : ℂ) * time z)) _
    (Complex.exp ((b : ℂ) * time z))]

/-- At a pair's growth boundary, pole order given by the intertwiners
between the top-rate unitary pieces. -/
theorem TopRate.pairPole {U V : Param (ZF K ι)} {d e : ℝ}
    (hp : TopRate d P U) (hq : TopRate e Q V) :
    RealPole (fun z ↦ (P.roots z).tensor ((Q.roots z).map conj))
      (d + e) (U.homDim V) := by
  induction hp with
  | add _ _ ih jh =>
    rw [homDim_add_left]
    convert ih.add jh using 1
    funext; simp
  | of a P ha up =>
    induction hq with
    | add _ _ ih jh =>
      rw [homDim_add_right]
      convert ih.add jh using 1
      funext; simp
    | of b Q hb uq =>
      have pole := pure_pole h a b up uq
      rcases ha.eq_or_lt with rfl|ha
      · rcases hb.eq_or_lt with rfl|hb
        · simpa using pole
        · rw [ite_eq_right hb.ne, homDim_zero_right]
          exact pole.raise (by simpa)
      · rw [ite_eq_right ha.ne, homDim_zero_left]
        exact pole.raise (add_lt_add_of_lt_of_le ha hb)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
