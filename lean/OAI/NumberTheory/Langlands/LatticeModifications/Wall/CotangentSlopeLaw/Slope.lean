module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cotangent
public import OAI.NumberTheory.Langlands.AG.EQC.Budget
public import OAI.NumberTheory.Langlands.AG.Tangent.Pure

/-!
# Weak slope bound for a pure panel coordinate

Given a pure tensor coordinate (with one panel repeated), the price from
funds absorbs the line's slope wherever this coordinate is nonzero.

The application pulls back to principal tests first; here only that case
is specified.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Tangent

def CotangentSlopeLaw : Prop :=
  ∀ {R : Roster} (S : Shape R) (j : S.Panel)
    {X : Space R.k} {G : GD X} [PerfectLocal R.p X] [PerfectLocal R.p G.arr] {f}
    (g : GD.Map G (S.gd 1) f)
    {ι : Type} {E : ι → EQC G} {i : ι} {m : ℕ} {L : ELine G}
    (_ : E i ≅ (EQC.pull g).obj (S.cotangent j).eqc)
    (c : EQC.word E (List.replicate m i) ⟶ L.sheaf),
    0 < m → FiberPure c →
    ∀ {a : EPicR G} {δ : ℝ}, 0 ≤ δ →
    ((EQC.pull g).obj (S.activePane j).dst.eqc).Funds R.p a δ →
    ∀ {x}, G.PrincipalPoint x → x ∈ QC.surjLocus c.hom →
    a + a + (δ / (m : ℝ)) • EPicR.cls L ∈ G.weakAt x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
