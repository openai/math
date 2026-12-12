module

public import OAI.NumberTheory.Vojta.Geometry.Height.ModelHeight
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import OAI.NumberTheory.Vojta.Geometry.Counting.Model
import OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace.Existence
import OAI.NumberTheory.Transcendence.Geo.Ideal.AffineSpace
import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
import OAI.NumberTheory.Transcendence.Geo.Blowup.Proper
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary

/-!
# Proper models extending a line bundle

We do not assume projectivity. Pass to the total space of the line bundle:
the pullback is effective, by the tautological section. Pre-immerse this
space into a proper scheme over the integers (spreading + Nagata).
Blow up the ideal of the closure of the effective divisor. The space
still maps in, and now the line extends. Take closure of the zero section
to obtain the desired model.
-/

open CategoryTheory AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Vojta.Geometry
namespace LineModel

variable {X P : Scheme.{0}}

lemma coord_regular {ι : Type} [Finite ι] {L : ι → X.Line}
    (T : Tot L) (i : ι) (x : T.space) :
    T.coord i x ∈ (T.space.Os x)⁰ := by
  obtain ⟨U, hx, u, hu⟩ := Tot.exists_frames L (T.π x)
  obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback
    (T.isPullback_chart U.ι u hu) ⟨_, hx⟩ x rfl
  subst x
  apply mem_nonZeroDivisors_of_injective ((T.chart U.ι u hu).bijective_mapOs y).1
  rw [← Scheme.Hom.rawMap_apply, Tot.chart_coord, Pi.mul_apply]
  exact mul_mem ((AffineSpace.chart y).coord.mem_nonZeroDivisors i)
    (Pi.isUnit_iff.mp ((u i).isUnit.map _) y).mem_nonZeroDivisors

open Scheme.IdealSheafData

lemma extend_effective [IsLocallyNoetherian P] (f : X ⟶ P)
    [QuasiCompact f] [IsPreimmersion f] {L : X.Line}
    {s : X.Raw} (hs : L.Reg s) (hr : ∀ x, s x ∈ (X.Os x)⁰) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ P), IsProper p ∧ ∃ g, g ≫ p = f ∧
      ∃ (M : Y.Line) (u : X.Rawˣ), (L / g.lineMap M).Reg (u : X.Raw) := by
  obtain ⟨I, hI⟩ := exists_ideal_line hs
  have hc : Cuts I L s := ⟨hs, hI⟩
  have h := hc.isCartier hr
  obtain ⟨Y, p, hp⟩ := (I.map f).exists_isBlowup
  obtain ⟨g, hg⟩ := (hp.universal f (by rwa [comap_map])).exists
  have hc' := (cuts_cartier hp.isCartier).comap g
  rw [← comap_comp, hg, comap_map] at hc'
  obtain ⟨u, hu, -⟩ := hc'.exists_iso hc h
  exact ⟨Y, p, hp.proper (I.map f).fg, g, hg, _, u, hu⟩

lemma preimm {Y : Scheme.{0}} (f : X ⟶ P) (g : P ⟶ Y)
    [IsPreimmersion (f ≫ g)] : IsPreimmersion f where
  toSurjectiveOnStalks := SurjectiveOnStalks.of_comp f g
  isEmbedding := .of_comp f.continuous g.continuous (f ≫ g).isEmbedding

public theorem exists_strict {K : Type} [Field K] [NumberField K]
    (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] (L : X.Line) :
    ∃ m : LineModel π L, IsIntegral m.Y ∧ Flat m.base := by
  obtain ⟨T⟩ := TotalSpace.assemblyStepTotExists (fun _ : Unit => L)
  have : IsSFT (T.π ≫ π) := {}
  obtain ⟨P, q, hq, f, hf, e⟩ := Model.preimmerse (T.π ≫ π)
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : QuasiCompact (f ≫ q) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp f q
  obtain ⟨Y, p, hp, g, hg, M, u, hu⟩ :=
    extend_effective f (T.reg ()) (coord_regular T ())
  have : IsPreimmersion (g ≫ p) := hg.symm ▸ hf
  have := preimm g p
  obtain ⟨z, hz, -⟩ := T.universal (𝟙 X) 0 (fun _ => LineBundle.reg_zero _)
  have : IsPreimmersion (z ≫ T.π) := by rw [hz]; infer_instance
  have := preimm z T.π
  obtain ⟨Z, hZ, r, hr, j, pb, k, hk⟩ := Model.takeClosure π (p ≫ q) (z ≫ g) (by
    rw [Category.assoc, ← Category.assoc g, hg, e, Category.assoc,
      ← Category.assoc, hz, Category.id_comp])
  refine ⟨⟨Z, r, hr, j, pb, k.lineMap M, Units.map z.rawMap.toMonoidHom u, ?_⟩,
    hZ, countCertificate.flat π r j pb⟩
  have h := hu.pull z
  rw [map_div, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hz,
    Scheme.Hom.id_lineMap, MonoidHom.id_apply, ← MonoidHom.comp_apply,
    ← Scheme.Hom.comp_lineMap, ← hk, Scheme.Hom.comp_lineMap] at h
  exact h

end LineModel
end OAI.NumberTheory.Vojta.Geometry
