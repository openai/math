module

public import OAI.NumberTheory.Langlands.Performance
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Raster
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RasterOps

/-!
# Detection by atoms at one priced grid

For comparing spectator sources in Paper 4 we will use a priced
grid on the new system. This lets us prove detection using positivity
at the atoms, as in `Album.Band.Fits.detects`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator

open Pair _root_.CategoryTheory DG

lemma pos_transfer
    {D D' : TriCat.{0}} {E E' : Ac.{0}}
    {Γ : AF D.ac E} {Γ' : AF D'.ac E'}
    {j : D ⥤ D'} (ex : TriCat.Exact j) (ℓ : AF E E')
    (R : ∀ X, IsoA (ℓ (Γ X)) (Γ' (ex.af X)))
    {X Y} (e : IsoA (ex.af X) Y)
    (h : Above Γ 0 (D.unpack X) ∧ Below Γ 0 (D.unpack X)) :
    Above Γ' 0 (D'.unpack Y) ∧ Below Γ' 0 (D'.unpack Y) := by
  have ok i (a : IsZeroA (obs Γ (D.unpack X) i)) :
      IsZeroA (obs Γ' (D'.unpack (ex.af X)) i) :=
    (ℓ.map_isZero a).of_iso
      ((R _).trans (Γ'.sampleIso (ex.shift (D.unpack X) i).some)).symm
  exact ⟨Above.of_iso (fun i b => ok i (h.1 i b)) e.untri,
    Below.of_iso (fun i b => ok i (h.2 i b)) e.untri⟩

set_option backward.isDefEq.lazyProjDelta false in
theorem detect
    {S E : Ac.{0}} [Tensor S] [Abel E] {D : DGCat.{0}} [Stable D]
    (x : Performance D S) (y : ActionA E S)
    {ι : Type} [Finite ι] {d : ι → ℕ} {p : Panel d} {c : Budget}
    (r : Raster p D.triCat E)
    (m : ∀ i, x.action.ModData y (r.view i))
    (good : (r.screen c).grid.Good)
    {seed} (pos : r.Pos seed)
    {a b} {f g : Mor (x.action seed a) (x.action seed b)}
    (h : ∀ i, (r.view i).map f = (r.view i).map g) :
    f = g := by
  have ok a : (r.screen c).grid.Pos (x.action seed a) :=
    (r.pos _ _).mpr fun i =>
      pos_transfer (x.actor a).exact (y.right a)
        (fun X => (m i).move X a) (.refl _) (pos i)
  apply good.hom_ext (ok a) (ok b)
  intro i
  change bipro.map _ = bipro.map _
  exact congrArg bipro.map (funext fun _ => h _)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator
