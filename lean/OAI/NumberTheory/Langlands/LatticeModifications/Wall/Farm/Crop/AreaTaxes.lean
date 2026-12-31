module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Area
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Taxes

/-!
# Ordinary sampling: cost of a marked domain
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Farm.Crop

open Sampling

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable {M : Model O T} {C : M.farm.Crop} {d : ℕ} {θ : M.farm.Current d} {μ : O.Tax}
variable {I : Finset C.ι} {s : M.farm.special.gd.Pixel}

lemma Patch.selects (a : C.Patch I s d θ μ) :
    M.deck.Selects s :=
  ⟨a.whole,a.stage.proper⟩

lemma Area.landing (a : C.Area I s d θ μ) :
    M.deck.Landing θ s (M.farm.slice d θ s) :=
  a.agrees

variable [Good (pt R.k)] [NeZero O.level]

lemma Area.taxi (a : C.Area I s d θ μ) (hd : C.dim = d) (hf : M.deck.Flow θ)
    {D : Setting R} {r : Reading D O} {wt}
    (hw : RootRate r wt μ) (L : EPicR M.farm.special.gd) :
    taxes M.deck r d s (EPicR.pull s.map L) wt ((∑ i ∈ I, C.load L i) * d.factorial) := by
  refine ⟨μ,_,_,rfl,hw,⟨θ,hf,a.landing⟩,?_⟩
  have h := a.cost (List.replicate C.dim L) (by simp [hd])
  rw [List.map_replicate] at h
  conv at h => rhs; rw [hd]
  exact (eq_div_iff (by positivity : (d.factorial : ℝ) ≠ 0)).mp h

end Farm.Crop
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
