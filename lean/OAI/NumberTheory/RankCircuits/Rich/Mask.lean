module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

open Growth HMeasure

variable {G : Scale}

/-- Mask off the complement arbitrarily. -/
theorem reval_support_congr {A : Obj} (μ : HMeasure A) [G.ModMass μ]
    {f g : A → G.R} (e : ∀ i ∈ supp μ, f i = g i) :
    reval μ f = reval μ g := by
  let val (p : (A → ℝˢ) → Prop) :=
    open Classical in if h : ∃ x, p x then G.res (heval μ h.choose) else 0
  exact congrArg val (by
    funext x; congr! 1; exact (forall_congr' fun i => forall_congr' fun h => by rw [e i h]))

namespace Mask
open Classical

variable {I : Obj.{u}} {D : I → Obj.{v}} {μ : ∀ i, HMeasure (D i)}
    [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)] {f : ∀ i, D i → G.R}

@[rich_reduce] def OverPetit (f : ∀ i, D i → G.R)
    (P : ∀ J : Obj.{max u v}, (J → G.R) → Prop) :=
  ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
    ∀ k : ∀ j, D (r j), Petit k → P J (fun j => f (r j) (k j))

theorem reduce (hd : Petit D) (hm : Petit μ) {P}
    (hf : OverPetit f P)
    (split : ∀ J : Obj.{max u v}, RichRules.DifRule (fun _ : J => G.R) (fun K _ => P K))
    (z : ∀ K, P K (fun _ => 0)) :
    ∃ g, UnderBox D g P ∧
      (fun i => reval (μ i) (f i)) = (fun i => reval (μ i) (g i)) := by
  refine ⟨fun i k => if h : k ∈ HFinset.pred (supp (μ i)) then
    f i (ival (isub k h)) else 0, ?_, funext fun i => reval_support_congr _ (fun k h => ?_)⟩
  · intro J r hr k hk
    refine split J _ _ _ (by rich) ?_ (fun _ _ _ _ => z _)
    intro K s hs h
    refine hf K (fun j => r (s j)) (by rich) _ ?_
    have inst : ∀ j, Testable (SupportObj (μ (r (s j)))) := fun _ => SlimSupport.test
    rich
  · simp only [dite_eq_left (show k ∈ HFinset.pred (supp (μ i)) by standardize with h; exact h),ival_isub]

@[rich 1100] theorem reval_reward (hd : Petit D) (hm : Petit μ)
    (hf : OverPetit f (fun _ => Reward)) :
    Reward (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => Reward.difRule) (by rich)
  rw [e]
  exact RichRules.reval_reward (by rich) (by rich) h

@[rich 1100] theorem reval_global (hd : Petit D) (hm : Petit μ)
    (hf : OverPetit f (fun _ => Global)) :
    Global (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => Global.difRule) (by rich)
  rw [e]
  exact RichRules.reval_global (by rich) (by rich) h

@[rich 1100] theorem reval_penalty (hd : Petit D) (hm : Petit μ)
    (hf : OverPetit f (fun _ => Penalty)) :
    Penalty (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => Penalty.difRule) (by rich)
  rw [e]
  exact RichRules.reval_penalty (by rich) (by rich) h

@[rich 1100] theorem reval_twoway (hd : Petit D) (hm : Petit μ)
    (hf : OverPetit f (fun _ => TwoWay)) :
    TwoWay (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => TwoWay.difRule) (by rich)
  rw [e]
  exact RichRules.reval_twoway (by rich) (by rich) h

end Mask
end OAI.NumberTheory.RankCircuits.NSA
