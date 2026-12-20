/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Meter
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Swap

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth Dynamo Tally

set_option synthInstance.maxSize 4096

variable {g G : Scale} {A : Arena G} {V : A.Obj}
  {S : Set V.Aut} {L M : Loss V} {X Y : V.Pt}

open IPred

variable {I : NSA.Obj.{0}} {F : I → Loss V}

variable [g.Small I]

private theorem from_singleton (q : g ≤ G) (μ : IPred I → G.R)
    (h : ∀ s i, i ∉ s → μ (IPred.plus i s) ≤ₐ[g.v] μ s)
    (i : I) (lμ : Legal μ := by legal) :
    μ fullP ≤ₐ[g.v] μ (IPred.plus i emptyP) := by
  have f : IPred.plus i fullP = fullP := by standardize; simp
  rw [← f]
  apply ipred_telescope_thru q (fun s => μ (IPred.plus i s))
  intro s k hk
  by_cases e : k = i
  · subst k
    rw [show IPred.plus i (IPred.plus i s) = IPred.plus i s by standardize; simp]
    rtrop
  rw [show IPred.plus i (IPred.plus k s) = IPred.plus k (IPred.plus i s) by
    standardize; funext; exact propext or_left_comm]
  exact h _ _ (by simp [e,hk])

variable [G.Small I]

variable {D : G.R}

omit [g.Small I] in
theorem Meter.one_cost (j : Meter g S X F (fun _ => 1) D) (i) :
    F i X ≤ₐ[g.v] D := by
  simpa [j.one] using j.bound (IPred.plus i emptyP)

/-- If circuit budget also doesn't exceed total forecast,
every singleton cost matches its forecast. -/
theorem Meter.no_surplus (j : Meter g S X F (fun _ => 1) D)
    (lF : Legal F)
    (n : Y.Near g X) (h : ∀ i, Responsive g S (F i) Y)
    (m : D ≤ₐ[g.v] Scale.sum (fun i => F i Y))
    (i : I) :
    F i X =ₐ[g.v] F i Y := by
  let f := fun k => F k Y
  have lf : Legal f := by legal
  have := j.legal_score
  have u := from_singleton j.le (fun s => cost f s - j.score s)
    (fun s k hk => by
      rw [cost_plus hk f]
      have t := j.step s k hk Y n (h k)
      rw [div_one] at t
      change f k ≤ₐ[g.v] _ at t
      xrtrop only [j.le,t]) i
  rw [cost_fullP,cost_plus (mem_emptyP i) f,cost_emptyP f,j.one,one_mul] at u
  unfold f at u
  xrtrop only [u,(h i).le n,m,j.bound fullP,j.le]

variable [A.BoxCompact] {w : Weights} {Z : Pin → V.Pt}

/-- Uncover a circuit. Assume
 * at optimizers exposing both the original objective and circuit,
   cost of the whole circuit (sum) matches a summary cost L exposed in the objective;
 * a meter budget on the circuit at the original optimizer (and small expansions)
   is L at the original optimizer.
Then each cost is responsive at the original optimizer. -/
theorem Studio.loop (s : Studio g S Z)
    (l : Exposed g S L M)
    (mute : ∀ i, Mute S (F i)) (lF : Legal F)
    (align : ∀ T, Exposed g S M T → Exposed g S (rsum F) T →
      L (T.prox w Z) =ₐ[g.v] rsum F (T.prox w Z))
    (bound : ∀ Y, Rise g S (M.prox w Z) Y →
      Nonempty (Meter g S Y F (fun _ => 1) (L (M.prox w Z))))
    (i : I) :
    Responsive g S (F i) (M.prox w Z) ∧
      ∃ T, Exposed g S M T ∧ Exposed g S (F i) T ∧ (T.prox w Z).Near g (M.prox w Z) := by
  have m := l.mod (s.cost_mod w M)
  have u : g.Mod (rsum F (M.prox w Z)).val := by
    obtain ⟨j⟩ := bound _ .refl
    rw [rsum_apply lF]
    vfocus_sum
    intro k
    rtrop only [m,j.one_cost k,(F k).nonneg (M.prox w Z)]
  obtain ⟨T,eM,e,n,b⟩ := s.swap l (Mute.rsum mute) u align
  have h (k) : Responsive g S (F k) (T.prox w Z) :=
    ((part_rsum mute lF k).exposed.trans e).responsive s w
  refine ⟨?_,T,eM,(part_rsum mute lF i).exposed.trans e,n⟩
  apply (h i).transfer n
  intro Y r
  obtain ⟨j⟩ := bound Y r
  rw [rsum_apply lF] at b
  exact j.no_surplus lF (n.trans (s.near r)) h (by rtrop only [b]) i

end OAI.NumberTheory.RankCircuits.Arena.Loss
