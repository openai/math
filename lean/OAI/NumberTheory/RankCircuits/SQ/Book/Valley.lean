module

public import OAI.NumberTheory.RankCircuits.Rich.Wealth
public import OAI.NumberTheory.RankCircuits.Rich.Optimization
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Convex
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Small

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ
open Growth NSA HX

set_option synthInstance.maxSize 4096
set_option autoImplicit false

variable {G : Scale}

theorem peak {κ : HX.Sig G} {C : HX G κ} [C.FullStock] {X : C.Obj}
    {A : Type*} {S : Space} [Law A S] [AllLegal A]
    (f : A → X.Sub → G.R) (lf : Legal f)
    (rf : ∀ (I : NSA.Obj.{3}) (a : I → A) (U : I → X.Sub),
      Petit a → Richly U → Reward (fun i => f (a i) (U i))) :
    ∃ U : A → X.Sub, Legal (fun a => f a (U a)) ∧ ∀ a V, f a V ≤ f a (U a) := by
  have ex (a : A) : ∃ U, ∀ V, f a V ≤ f a U := by
    obtain ⟨U,_,m⟩ := (stocked_sub (fun _ : fixed Unit => X)).max (fun _ => f a)
      (fun _ _ _ _ hx => rf _ (fun _ => a) _ (by rich) hx)
    exact ⟨_,m (std ())⟩
  choose U m using ex
  refine ⟨U, ?_, m⟩
  legal_intro I a ha
  obtain ⟨V,l,n⟩ := (stocked_sub (fun _ : I => X)).max (fun i => f (a i))
    (fun _ j _ _ hx => rf _ (fun i => a (j i)) _ (by rich) hx)
  have e : (fun i => f (a i) (U (a i))) = fun i => f (a i) (V i) :=
    funext fun i => le_antisymm (n i _) (m _ _)
  rw [e]
  legal

theorem reward_same_sum {I : NSA.Obj} {J : Type*} (s : Finset J)
    {f : I → J → G.R} (h : ∀ j, Reward (fun i => f i j)) :
    Reward (fun i => ∑ j ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rich
  | @insert a s e ih => simp only [Finset.sum_insert e]; exact (h a).add ih

theorem penalty_same_sum {I : NSA.Obj} {J : Type*} (s : Finset J)
    {f : I → J → G.R} (h : ∀ j, Penalty (fun i => f i j)) :
    Penalty (fun i => ∑ j ∈ s, f i j) := by
  simpa only [Penalty, Finset.sum_neg_distrib] using
    reward_same_sum s (f := fun i j => -f i j) h

end OAI.NumberTheory.RankCircuits.SQ
