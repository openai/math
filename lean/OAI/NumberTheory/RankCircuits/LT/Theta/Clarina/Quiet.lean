module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Packet
public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Filter Topology XL.Auto GL2
open scoped Real ComplexConjugate ComplexOrder
namespace Theta.Clarina


def weight (g : GL2 ℂ) : ℂ := ‖(det g : ℂ)‖

@[fun_prop] lemma continuous_weight : Continuous weight := by unfold weight; fun_prop

lemma weight_ne (g : GL2 ℂ) : weight g ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Arch.det_norm_pos g).ne'

lemma weight_scalar (g : GL2 ℂ) : weight (scalar (rise g)) = R g := by
  simp [weight,rise_norm]

def Quiet (D : Amp (GL2 ℂ)) : Prop :=
  ∀ v, D (fun k => G (size (row v k))) = 0

/-- Suppose `F` center-invariant and vanishes against all quiet tests
after removing a determinant factor. Then any knob (`A` satisfying
invariance and a normalization) fixes the value at one. -/
lemma calm (A : Amp (GL2 ℂ)) (hs : ∀ k ∈ Arch.orth ℂ, Amp.point k * A = A)
    (hm : A (fun g => weight g / R g) = 1)
    {F : GL2 ℂ → ℂ} (hF : Continuous F)
    (hc : ∀ z, F (scalar z) = F 1)
    (hz : ∀ D, Quiet D → D (fun g => F g / weight g) = 0) :
    A F = F 1 := by
  let B := A.weigh weight
  let p g := scalar (rise g)
  have hp : Continuous p := by unfold p; fun_prop
  let D := B - B.push p
  have cmp {f : GL2 ℂ → ℂ} (hf : Continuous f) :
      D f = 0 ↔
      A (fun g => weight g * f g) = A (fun g => weight g * f (p g)) := by
    dsimp only [D,B]
    rw [Amp.sub_apply,sub_eq_zero,Amp.push_apply _ hp hf,
      Amp.weigh_apply _ continuous_weight hf,
      Amp.weigh_apply _ continuous_weight (by fun_prop)]
  have q : Quiet D := by
    intro v
    obtain ⟨k,hk,hr⟩ := turn v
    rw [cmp (by fun_prop)]
    conv_lhs =>
      rw [← hs k hk,Amp.mul_apply _ _ (by fun_prop), Amp.point_apply _ (by fun_prop)]
    refine congrArg _ (funext fun g => ?_)
    simp [hr,p,size_scalar,rise_norm,weight,Arch.orth_det hk]
  have hf : Continuous (fun g => F g / weight g) := hF.div continuous_weight weight_ne
  have hw : Continuous (fun g => weight g / R g) :=
    continuous_weight.div (by fun_prop) R_ne
  calc
    _ = A (fun g => weight g * (F g / weight g)) := by
        refine congrArg _ (funext fun g => ?_)
        have := weight_ne g
        field_simp
    _ = _ := (cmp hf).mp (hz D q)
    _ = F 1 * A (fun g => weight g / R g) := by
        rw [← Amp.eval_left _ _ hw]
        refine congrArg _ (funext fun g => ?_)
        simp only [p,hc,weight_scalar]
        ring
    _ = F 1 := by rw [hm,mul_one]

end Theta.Clarina
end OAI.NumberTheory.RankCircuits.LT
