module

public import OAI.NumberTheory.Langlands.Carpet
public import OAI.NumberTheory.Langlands.LatticeModifications.BSSpace
public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Velvet comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG CategoryTheory

variable {k : Type} [CommRing k]

open Space
section

variable {m : ℕ} {w : Fin m → ℕ} {M N : QC (pt k)} (e : M ≅ N)

abbrev FlagAt (M : QC (pt k)) (w : Fin m → ℕ) (A : CommAlgCat.{0} k) :=
  FlagPoint A (M.obj (A := A) ()) w

def relace {A} (x : FlagAt M w A) : FlagAt N w A :=
  FlagPoint.map (IsBC.equiv (QC.appEquiv e ())) x

set_option backward.isDefEq.respectTransparency.types false in
lemma relace_natural {A B} (φ : A ⟶ B) (x : FlagAt M w A) :
    relace e (FlagPoint.map (M.isBC φ rfl) x) =
    FlagPoint.map (N.isBC φ rfl) (relace e x) := by
  apply FlagPoint.ext
  funext i
  rw [relace, relace, FlagPoint.map_F, FlagPoint.map_F, FlagPoint.map_F, FlagPoint.map_F,
    ← spanMap_comp, ← spanMap_comp]
  exact congrArg (spanMap · (x.F i)) (LinearMap.ext (e.hom.naturality φ rfl))

lemma unlace {A} (x : FlagAt M w A) : relace e.symm (relace e x) = x := by
  apply FlagPoint.ext
  funext i
  rw [relace, relace, FlagPoint.map_F, FlagPoint.map_F, ← spanMap_comp]
  exact Eq.trans (congrArg (spanMap · (x.F i))
    (LinearMap.ext (QC.appEquiv e ()).symm_apply_apply)) spanMap_id

end
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG CategoryTheory Rialto Space

variable {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)

section
variable {k : Type} [CommRing k] (M : E → QC (pt k))


/-- Map to Carpet induced by a frame. -/
def dressVelvet (e : ∀ b, warpBundle k n ≅ M b) :
    a.velvet k ⟶ a.Carpet M where
  app x := ⟨(), fun b => relace (e b.val.factor) (x b)⟩
  naturality {_ B} _ _ :=
    congrArg (fun u => (⟨(), u⟩ : a.Carpet M B)) (funext fun _ => relace_natural ..)

lemma dressVelvet_iso (e : ∀ b, warpBundle k n ≅ M b) :
    IsIso (a.dressVelvet M e) := by
  refine ⟨⟨{ app := fun x b => relace (e b.val.factor).symm (x.2 b)
             naturality := fun _ _ => funext fun _ => relace_natural .. }, ?_, ?_⟩⟩
  · ext A x : 1
    exact funext fun _ => unlace ..
  · ext A x : 1
    exact congrArg (fun u => (⟨(), u⟩ : a.Carpet M A))
      (funext fun b => unlace (e b.val.factor).symm (x.2 b))

end

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

def LegitVelvet (M : E → QC (pt k)) (f : a.velvet k ⟶ a.Carpet M) : Prop :=
  IsIso f ∧ ∀ (b : a.Block) (i : b.val.Edge), (b.val.step i).factor = b.val.factor →
    A.pull f (chern (a.strand M b i).obj 1) =
      let x := c1 (a.ruff k (b.val.edge i))
      if (b.val.step i).down then x else -x

variable (k) in
class VelvetAPI : Prop where
  legit {n : ℕ} {E : Type} {w : List (Step n E)}
    (a : Mosaic w) (M : E → QC (pt k)) (rank : ∀ e, (M e).HasRank n) :
    ∃ f, a.LegitVelvet M f
  dress {n : ℕ} {E : Type} {w : List (Step n E)}
    (a : Mosaic w) (M : E → QC (pt k)) (e : ∀ b, warpBundle k n ≅ M b) :
    a.LegitVelvet M (a.dressVelvet M e)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
