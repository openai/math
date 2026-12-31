module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare

/-!
# Tango from any single-depth issuance
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade

open AG AG.Space Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ}
    [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
    {i : R.I} {made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word}
    {m : Brocade S} {c : m.Seal A.D} {j : ℕ} {r : Regalia S.Panel}

-- Composite definitional equalities in the payment comparison
set_option backward.isDefEq.lazyProjDelta false

lemma Issues.tango {n}
    (paid : m.Issues A d c j r i made n)
    (armed : A.Armed) {u} (hu : d.Lifts u) :
    A.Tango d i j made := by
  have : Nonempty A.Rig := armed.policy.inhabited
  have : IsDirectedOrder A.Rig := ⟨armed.upper⟩
  intro U coin hs
  obtain ⟨x,v,w,s,a,b,-,e⟩ := (paid u hu U coin hs).exists
  refine ⟨x,a.active,s,a.eligible,⟨v,w,n,n.2,a.sum,⟨_,b.win⟩,⟨_,b.other⟩⟩,?_⟩
  intro μ h
  rw [μ.cost_apply]
  exact e μ h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade
