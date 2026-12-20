module
public import OAI.NumberTheory.RankCircuits.SQ.Penalty
public import OAI.NumberTheory.RankCircuits.Rich.Meet

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096
set_option autoImplicit false

open HX.Obj

variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} [H.Wealth]
  {I : NSA.Obj.{0}} {P : NSA.Obj.{3}}
  {V : P → H.Obj} {A : ∀ p, I → (V p).Sub}

namespace HP

attribute [local rich_unfold] cols constraints K response

@[rich] theorem rich_mask {t : P → Token G I} (hv : Petit V)
    (ha : Richly A) (ht : Petit t) :
    Richly (fun p => mask (A p) (t p)) := by
  unfold mask
  rich

end HP

variable [Testable I]

theorem penalty_low [Nonempty I] {f : P → I → G.R} (l : Legal f)
    (r : Penalty (fun x : P ×ᵢ I => f (ifst x) (isnd x))) :
    Penalty (fun p => low (f p)) := by
  have h (p : P) := low_spec (show Legal (f p) by legal)
  refine Reward.is_max (f := (fun p i => -f p i))
    (fun p i => neg_le_neg ((h p).2 i)) (fun p => ?_) r
  obtain ⟨i,e⟩ := (h p).1
  exact ⟨i,by rw [e]⟩

@[rich] theorem penalty_penalty [HFinite I] [Nonempty I] [Testable (HP.Hist G I)]
    {c : P → G.R} (hv : Petit V)
    (ha : Richly (fun p i => A p i)) (hc : Petit c) :
    Penalty (fun p => penalty (c p) (A p)) := by
  change Richly A at ha
  unfold penalty
  refine penalty_low (by rich) ?_
  unfold expected toll avg
  rich

end OAI.NumberTheory.RankCircuits.SQ
