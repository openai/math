module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fresco
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market

/-!
# Tuning a plaque creator to the actor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open AG AG.Space Lab DG Denouement Filter

variable {R : Roster} {S : Shape R}
    [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]

def Tango (A : Ordnance S) {σ : Type} [Finite σ] (d : Dial S σ)
    (i : R.I) (j : ℕ) (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word) : Prop :=
  ∀ (U) (_ : A.D.Coin U) (hs : A.D.plaques.diagram ⁻¹' U ∈ A.D.plaques.small),
    ∃ x, (A.alcove d).shelf.Active x ∧
    ∃ s, ((A.alcove d).q x).dir.Eligible s ∧ Split ((A.alcove d).q x).dir.desk s ∧
      ∀ μ, (A.alcove d).Trusted μ →
        μ x s = μ.cost i j made (A.D.plaques.chip hs)

namespace ChartBook.Bounty

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

variable {A : Ordnance S} {σ : Type} [Finite σ] {V : Venue (orthant σ)}
    {d : Dial S σ} {p : (A.alcove d).Bounty V} {F : Submodule ℂ (V.C.Obj → ℂ)}
    {i : R.I} {made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word}
    {j : ℕ}

theorem Glow.price_chip (h : p.Glow F)
    (trusted : ∀ X, (A.alcove d).Trusted (p.stamp X))
    (makes : A.Tango d i j made)
    {U} (coin : A.D.Coin U)
    (hs : A.D.plaques.diagram ⁻¹' U ∈ A.D.plaques.small) :
    (fun X => p.price i j made X (A.D.plaques.chip hs)) ∈ F := by
  obtain ⟨_,a,_,b,c,e⟩ := makes U coin hs
  refine (congrArg (· ∈ F) ?_).mp (h a b c)
  funext X
  exact e _ (trusted X)

end ChartBook.Bounty
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
