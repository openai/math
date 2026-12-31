module

public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.LaunchClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble.Composition
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HomeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WarmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PalmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure

/-! # Ensemble warrant (in the setting of Compact) -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG Space Wall WT
open scoped AG.Concrete

theorem ensemble {R : Roster} [Good (pt R.k)] [MarkProper R.p R.k R.n R.E] [ReelBase R]
    [Subsingleton R.I]
    {S : Shape R} {A : Ordnance S}
    (r : Roomy A) (p : A.D.Portrait) {σ : Type} [Finite σ] {d : Dial S σ}
    (hd : d.Valid)
    {a : ℕ} {i : R.I} (j : ℕ) {ι : Type} (e : ι → (S.profile i).Aux → ℕ)
    (x : ι → Input S i a) (B : Finset ι) :
    Ensemble.Measures A d j e x B := by
  obtain ⟨_,_,_,_,_,_,t⟩ := compact_charge R
  have := crownAPI S
  have := chowField R.k R.p
  exact Ensemble.measures t r p hd j e x B

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
