module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Pole
public import OAI.NumberTheory.Transcendence.Curves.Cobar.TateSpec

/-!
# Path motives are mixed Tate

Ordinary paths on rationally punctured affine lines. Use the layer tower of
the cobar complex. This is effective and doesn't require any vanishing input.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Curves Curves.Cobar DAgm

variable {k : Type} [Field k]

lemma isMT_path {U : SmFT k} (x y : 𝟙_ _ ⟶ U)
    (h : IsMT ((Pole.Rel x)⟦(-1:ℤ)⟧)) (n : ℕ) :
    IsMT ((Q k).obj (path x y n)) := by
  have b (m : ℕ) : IsMT (((Q k).obj (block x m))⟦-(m:ℤ)⟧) := by
    induction m with
    | zero =>
      exact (IsMT.line 0).iso ((shiftFunctorZero _ ℤ).app (𝟙_ (DAgm k))).symm
    | succ m ih =>
      rw [show -(m.succ:ℤ) = -(m:ℤ)+ -1 by omega, block_succ]
      exact (ih.tensor h).iso (DAgm.tensorShift ..)
  have l (m : ℕ) : IsMT ((Q k).obj (layer x m (point y))) :=
    (b m).iso ((shiftFunctor (DAgm k) (-(m:ℤ))).mapIso ((Q k).mapIso (pointL y (block x m)).symm))
  induction n with
  | zero =>
    exact (IsMT.line 0).iso ((Q k).mapIso (baseIso x (point y) ≪≫ pointIso y).symm)
  | succ n ih =>
    have r : IsMT ((((Q k).obj (path x y n))⟦(-1:ℤ)⟧)⟦(1:ℤ)⟧) :=
      ih.iso (((shiftFunctorZero _ ℤ).app _).symm ≪≫ (shiftFunctorAdd _ (-1:ℤ) 1).app _)
    exact ((l (n+1)).ext r (coneVert (attach x n (point y))).right).iso
      ((Q k).mapIso (lastIso x n (point y)).symm)

open Polynomial

lemma isMT_pole {α : Type} [Finite α] (p : α ↪ k) (x y : 𝟙_ _ ⟶ poleSm p) (n : ℕ) :
    IsMT ((Q k).obj (path x y n)) := by
  let L := poleLine p
  let i : poleSm p ⟶ SmFT.line k :=
    ⟨⟨Sp.map (algebraMap k[X] L.R), by
      change _ ≫ Sp.map (algebraMap k k[X]) = Sp.map (algebraMap k L.R)
      rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq]⟩⟩
  have : IsOpenImmersion i.base.hom :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R:=.of k[X]) L.d
  have g : Pole.Good (SmFT.line k) (Pole.D L.d) :=
    Pole.good_finset (Set.finite_range p).toFinset
  exact isMT_path x y (Pole.reduced x i (g.transport i
    (TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range L.R L.d).symm))) n

end OAI.NumberTheory.Transcendence.MixedTate.MT
