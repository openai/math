module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Liftable
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Weaken

/-! # Base change and restriction to archimedean systems -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Groups AlgebraicGeometry

variable {K L : IntermediateField ℚ ℂ}

theorem FrameRule.weaken_geometric {I J : Type*}
    (R : FrameRule K I) (S : FrameRule L J)
    (h : K ≤ L) (u : J → I) (hs : ∀ j, R.slot (u j) = S.slot j) :
    R.Geometric.Weaken L u = S.Geometric := by
  have e {n : Type} [DecidableEq n] [Fintype n]
      {X : Cell (SchFT ℚ)} {i} (r : X.Frames (algebraMap ℚ ℂ) i n) :
      (R.obj r).restrict L u = S.obj r :=
    RSys.ext rfl (funext fun j => by
      change (R.slot (u j)).mat r = (S.slot j).mat r
      rw [hs])
  apply RSys.Pred.generate_weaken_eq h u
  · rintro _ _ _ _ ⟨X,i,r,rfl⟩
    exact ⟨X,i,r,(e r).symm⟩
  · rintro _ _ _ _ ⟨X,i,r,rfl⟩
    exact ⟨_, ⟨X,i,r,rfl⟩, e r⟩

variable (pp : Deep.PP)

theorem weaken_arch (h : K ≤ L) :
    (ArchGeometric K).Weaken L id = ArchGeometric L :=
  FrameRule.weaken_geometric _ _ h _ (fun _ => rfl)

theorem weaken_geometric (h : K ≤ L) :
    (GeometricAt pp K).Weaken L (RI.res h) = GeometricAt pp L :=
  FrameRule.weaken_geometric _ _ h _ (by intro j; cases j <;> rfl)

theorem weaken_geometric_hod (h : K ≤ L) :
    (GeometricAt pp K).Weaken L RI.hod = ArchGeometric L :=
  FrameRule.weaken_geometric _ _ h _ (fun _ => rfl)

theorem liftable_geometric (L) :
    Liftable (Geometric pp) L = ArchGeometric L :=
  weaken_geometric_hod pp bot_le

section
variable {pp} {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}

lemma GeometricAt.base (hx : GeometricAt pp K X) (h : K ≤ L) :
    GeometricAt pp L (X.base h) := by
  rw [← weaken_geometric pp h]
  exact RSys.Pred.weaken_restrict hx _ _

lemma GeometricAt.arch (hx : GeometricAt pp K X) (h : K ≤ L) :
    ArchGeometric L (X.restrict L RI.hod) := by
  rw [← weaken_geometric_hod pp h]
  exact RSys.Pred.weaken_restrict hx _ _

lemma GeometricAt.descend (hx : GeometricAt pp K X) :
    ∃ (m : FI) (Y : Sys ⊥ m), GeometricAt pp ⊥ Y ∧ X.Subquotient (Y.base bot_le) := by
  rw [← weaken_geometric pp bot_le] at hx
  exact hx

end

lemma ArchGeometric.liftable {n : Type} [DecidableEq n] [Fintype n] {X : RSys K HT n}
    (hx : ArchGeometric K X) :
    Liftable (Geometric pp) K X := by rwa [liftable_geometric]

theorem geoClosed_geometric : GeoClosed (Geometric pp) where
  tens K _ := (sysRule pp K).closed
  base hx := GeometricAt.base hx
  descend hx := GeometricAt.descend hx

end OAI.NumberTheory.Transcendence.MumfordTate
