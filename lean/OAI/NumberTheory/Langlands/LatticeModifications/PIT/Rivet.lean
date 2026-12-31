module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open Supply DG Filter
variable {I D : Type} {M : Machine I}

open _root_.CategoryTheory
variable [AddCommGroup D] {eff : D → Prop} {G : Grove M} {C : Type*} [Category* C]

local notation "σ" => Grove.shoot G eff
local notation "S" => Shoot.Same G.hedge.st.U

/-- In the static-width arguments we want the generator-arrow action
on a seed graph to respect relations on *named* edges. No assumption
that every composite is itself an edge. -/
structure Rivet (y : (G.seeds eff).Rep C) : Prop where
  same {a b} {f g : (G.seeds eff).edge a b} : S (σ f) (σ g) → y.map f = y.map g
  refl {a} {f : (G.seeds eff).edge a a} : S (σ f) (.id _ _) → y.map f = 𝟙 _
  seq {a b c} {f : (G.seeds eff).edge a b} {g : (G.seeds eff).edge b c}
    {h : (G.seeds eff).edge a c} :
    S ((σ f).seq (σ g)) (σ h) → y.map f ≫ y.map g = y.map h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
