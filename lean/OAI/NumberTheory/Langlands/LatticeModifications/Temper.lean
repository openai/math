module

public import OAI.NumberTheory.Langlands.Probe.CurryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Look

/-!
# Pencils at a left slice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG Probe AxisSum _root_.CategoryTheory

variable {ι σ τ : Type} [Fintype σ] [Fintype τ]
  {d : σ → ℕ} {e : τ → ℕ}
  {s : Lab.Stencil (σ ⊕ τ) ι} {l : Lab.Stencil σ ι}

def Lab.Stencil.EdgeL (s : Lab.Stencil (σ ⊕ τ) ι) (l : Lab.Stencil σ ι) (y : τ → ℚ) :=
  ∀ x, s.label (Sum.elim x y) = l.label x

namespace Test.Pencil

variable {S : Test ι} (P : S.Pencil (Sum.elim d e) s)
  (y : τ → ℚ) (c : s.EdgeL l y)

@[instance_reducible]
def left (c : s.EdgeL l y) : S.Pencil d l where
  f := lineL d e y ⋙ P.f
  rank x := P.rank (Sum.elim x y)
  label x := (P.label _).trans (c x)
  koszul x i _ h := by
    rw [← Functor.assoc, lineL_cube]
    exact P.koszul _ _ h

theorem view_left : (P.left y c).view = P.view.comp (cpx.map (lineL d e y)).enh := by
  change S.q.comp (cpx.map (_ ⋙ _)).enh = _
  rw [cpx.map_comp,Strict.comp_enh,← DGCat.Obj.comp_assoc]
  rfl

variable [RoofLaw]

theorem arm_left : (P.left y c).arm = (resL d e y _).obj P.arm := by
  apply (spec ℚ d).under_injective
  refine Eq.trans ?_ ((admitsL d e y).under_pull P.arm).symm
  rw [arm, arm]
  unfold ofKS
  rw [KillSpec.under_lift, KillSpec.under_lift, view_left]

theorem light_left (M) : (P.left y c).light M =
    P.light M ≫ DMap.mk (resL d e y _).enh := by
  rw [light, light, arm_left]
  unfold resL
  rw [DGCat.Obj.pull_pre, Strict.comp_enh, DMap.mk_comp]

end Test.Pencil

namespace Studio
variable [RoofLaw]
variable (U : Studio ι) (K : Lab ι) (b : Seal.Mode) (Y : Mint U.heart)
  (P : U.test.Pencil (Sum.elim d e) s) (y : τ → ℚ) (c : s.EdgeL l y)

/-- The left-slice lamp is exactly restriction as a derived map. -/
theorem lamp_left :
    U.lamp K b Y (P.left y c) =
      U.lamp K b Y P ≫ DMap.mk (resL d e y _).enh := by
  rw [lamp, lamp, P.light_left, Category.assoc]

end Studio

end OAI.NumberTheory.Langlands.LatticeModifications
