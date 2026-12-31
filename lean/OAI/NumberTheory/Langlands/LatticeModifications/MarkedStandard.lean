module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Classes
public import OAI.NumberTheory.Langlands.AG.ChowPoint

/-! # Standard vacuum insertion -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
variable {u v w : List (Step n E)} {T U : Space k}

variable (p k n σ) in
/-- Standard marked point on the empty-word component. -/
def marked.std : pt k ⟶ marked p k σ ([] : List (Step n E)) :=
  (markedSub ..).lift (latSpace.stdHom .. ≫ chain.nil ..) (fun _ => by
    constructor
    · exact (latSpace.F_std ..).symm
    · exact .refl _)

namespace MarkCH

variable [Finite E] [ChowBM k] [Biv (Space k)]
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)

def point (x : pt k ⟶ marked p k σ w) : W →ₗ[ℂ] MarkCH ρ w :=
  of ρ (.id _) x (ptClass k)

/-- Vacuum insertion. -/
def std : W →ₗ[ℂ] MarkCH ρ [] := point ρ (marked.std ..)

variable [Good (pt k)] [ChowPointAPI k]

lemma point_mem (x : pt k ⟶ marked p k σ w) (m : W) :
    point ρ x m ∈ grade ρ w 0 :=
  Coin.mem_grade _ _ _ _ (pt_duality k).degree _

lemma std_mem (m : W) : std ρ m ∈ grade ρ [] 0 := point_mem ..

end MarkCH
end OAI.NumberTheory.Langlands.LatticeModifications
