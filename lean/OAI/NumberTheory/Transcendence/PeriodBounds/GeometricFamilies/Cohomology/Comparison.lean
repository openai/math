module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.HodgeCoordinates
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Weights
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Bundle
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Compatibility
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Geo.Point.Aff

/-!
# CohomologyFiberLaws: assembly

Final ingredient: W is flat. Uses/adapts this project throughout;
here we specialize `steady` to Markings.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Groups MarkedSystems Geo Betti Cell

namespace Sway

variable {H : Hall} {n : Type} [Fintype n] {X : Cell (SchFT H.A)} {i : ℤ}
    (m : Marking H n X i)

abbrev track (a : C(I, H.Mark)) := (H.seat.comp H.loc).comp a

lemma liftBetti (a : C(I, H.Mark)) (v : n → ℂ) :
    ∃ z, ∀ t, X.evB ℂ i (track a) t rfl z = betti (m.b (a t)) v := by
  choose c hc using m.flat a
  let f := (algebraMap ℚ ℂ).toAddMonoidHom
  refine ⟨∑ j, v j • X.postS _ i f (c j), fun t => ?_⟩
  simp only [map_sum, map_smul, betti, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
  rw [← hc j t]
  exact (X.postS_evB ℚ i (track a) f t rfl (c j)).symm

lemma seat_base (x : H.Pt) :
    (SFT.aff H.E H.A).π.pt (H.seat x) = Sp.pt (algebraMap H.E ℂ) :=
  hol_pt_comp (RingHom.ext x.commutes)

variable [Mixed] [AnRegular] [StiffGeometry] [DecidableEq n]

lemma criterion (hX : Compatible X) (a : C(I, H.Mark)) (v : n → ℂ) (w : ℤ) :
    ∃ q : Prop, ∀ t {M : MHS n}, FitsMHS _ (m.b (a t)) M → (v ∈ M.W w ↔ q) := by
  obtain ⟨D, ⟨g⟩⟩ := hX
  obtain ⟨z, hz⟩ := liftBetti m a v
  obtain ⟨q, hq⟩ := steady (SFT.aff H.E H.A) (track a) (fun t => seat_base _) D
    (pullS _ ℂ i g.hom z) w
  refine ⟨q, fun t M h => ?_⟩
  have e := hol_pt_comp (RingHom.id_comp (H.loc (a t)).toRingHom)
  rw [(h _ _ e (((bare D).isCart_bc _).rcomp g.hom)).1 w, Submodule.mem_comap,
    LinearMap.comp_apply]
  erw [Along.pullB_rcomp ℂ i e ((bare D).bc _) g.hom ((betti (m.b (a t))) v)]
  have test := hq t (s := H.seat (H.loc (a t))) rfl _ _ e
  rw [← pullS_evB] at test
  rw [← hz t]
  exact test

lemma weight (hX : Compatible X) (s t : H.Mark) {M M' : MHS n}
    (h : FitsMHS _ (m.b s) M) (h' : FitsMHS _ (m.b t) M') :
    M.W = M'.W := by
  let a := PathConnectedSpace.somePath s t
  ext w v
  obtain ⟨q, hq⟩ := criterion m hX a.toContinuousMap v w
  exact (hq 0 (a.source.symm ▸ h)).trans (hq 1 (a.target.symm ▸ h')).symm

end Sway

public theorem CohomologyFiberLaws.of_prerequisites [Mixed] [LogFam.EvalFacts]
    [AnRegular] [StiffGeometry] [Tagging] :
    CohomologyFiberLaws where
  mhs := mhs_existsUnique
  along := keeps_along
  map := keeps_pull
  delta := keeps_delta
  bundle := drcoho_compatible
  weight h m := Sway.weight m h

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
