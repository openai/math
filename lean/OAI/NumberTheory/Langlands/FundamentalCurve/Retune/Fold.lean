module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Change
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PositionSite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Global

/-! Pullback on sections given testwise bijections. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites

variable {k l : Type} [Field k] [Field l]

open Opposite

variable {e : Retag k l} {D : Display l}
  {R : Type} [Ring R]
  {F : (e.site D).Testᵒᵖ ⥤ ModuleCat R}
  {G : D.Testᵒᵖ ⥤ ModuleCat R}

structure Fold (F : (e.site D).Testᵒᵖ ⥤ ModuleCat R) (G : D.Testᵒᵖ ⥤ ModuleCat R) where
  cast (X) : F.obj (op X) ≃ G.obj (op ((e.visit D).obj X))
  natural {X Y} (f : Y ⟶ X) (x) :
    cast Y (F.map f.op x) = G.map ((e.visit D).map f).op (cast X x)

namespace Fold
variable (u : Fold F G)

def down (x : Γₘ G) : Γₘ F :=
  .mk (fun X => (u.cast X).symm (x.app _)) fun {X} _ f => (u.cast X).injective (by
    rw [u.natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply, x.natural])

lemma cast_app (x X) : u.cast X ((u.down x).app X) = x.app _ :=
  (u.cast X).apply_symm_apply _

lemma injective : Function.Injective u.down := by
  intro x y h
  ext Y
  obtain ⟨X,rfl⟩ := (e.visit_reindex D).obj.2 Y
  rw [← u.cast_app, ← u.cast_app, h]

lemma surjective : Function.Surjective u.down := by
  intro x
  have h := e.visit_reindex D
  obtain ⟨y,p⟩ := onto (Y := fun X => G.obj (op X)) h.obj (fun X => u.cast X (x.app X))
  have hy : ∀ {X Y} (f : X ⟶ Y), G.map f.op (y Y) = y X := by
    intro X Y f
    obtain ⟨X,rfl⟩ := h.obj.2 X
    obtain ⟨Y,rfl⟩ := h.obj.2 Y
    obtain ⟨f,rfl⟩ := h.map.2 f
    rw [p,p,← u.natural,x.natural]
  refine ⟨.mk y hy, Γₘ.ext fun X => (u.cast X).injective ?_⟩
  exact (u.cast_app ..).trans (p X)

lemma bijective : Function.Bijective u.down := ⟨u.injective,u.surjective⟩

end Fold

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
