module

public import OAI.NumberTheory.Transcendence.Geo.Affine.CellCover
public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareMaps
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareForms
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms

/-! # Thin pullback and affine vanishing via de Rham comparison
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Geo Cell

attribute [local irreducible] Cell.coh Cx.Hom.H Geo.naive

namespace Cell

lemma pullB_zero_of_forms [Comparison] {K : Type} [Field K] (s : K →+* ℂ)
    {X Y : Cell (SchFT K)} (f : X ⟶ Y) {i : ℤ}
    (sm : ∀ j, Smooth (Y.X j).π) (aff : ∀ j, IsAffine (Y.X j).X)
    (h : (pull (NΓ K) f).H i = 0) :
    pullB (Sp.pt s) ℚ i f = 0 := by
  have : pullD i f = pullD i (0 : X ⟶ Y) := by
    rw [pullD_zero]
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (Y.fromForms_bijective s sm aff i).2 x
    rw [pullD_fromForms, h, AddMonoidHom.zero_apply, map_zero]
    rfl
  rw [(pullD_eq_iff s i f 0).mp this]
  exact pullS_zero ..

end Cell

theorem TopAffine.ThinPull.assemblyStep : Comparison → TopAffine.ThinPull := by
  intro _ K _ _ _ s i D A f sm _ sma aff low
  apply pullB_zero_of_forms s f sma aff
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, pull_NΓ_low f i sm aff low, AddMonoidHom.zero_apply, Cx.cl_zero]
  rfl

theorem WeakLefschetz.Affine.assemblyStep : Comparison → WeakLefschetz.Affine := by
  intro _ K _ s X sm aff i hi
  have := NΓ_subsingleton_high X hi
  have : Subsingleton (((single X).coh (NΓ K)).H i) :=
    (Cx.iso_qiso (cohSingleIso (NΓ K) X) i).1.subsingleton
  have hz := pullB_zero_of_forms s (𝟙 (single X)) (i := i)
    (fun _ => sm) (fun _ => aff) (AddMonoidHom.ext (fun _ => Subsingleton.elim _ _))
  rw [pullB,pullS_id] at hz
  have : Subsingleton ((single X).HB (Sp.pt s) ℚ i) :=
    ⟨fun x y => (DFunLike.congr_fun hz x).trans (DFunLike.congr_fun hz y).symm⟩
  exact (singleB (Sp.pt s) ℚ i X).surjective.subsingleton

end OAI.NumberTheory.Transcendence
