module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Color
public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
import OAI.NumberTheory.Langlands.AG.Ops
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.Preirreducible
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.IntegralChart

/-!
# Geometry activations: meadow roof, closed points, verdant pull
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

public lemma roofs (G : Ground) [ChartDimAPI G.k] [ChartedNormalizationAPI G.k]
    (qp : ∀ (ι : Type) [Finite ι], PerfectQP (G.meadow ι)) :
    RoofLaw G where
  meadow ι _ := by
    apply existence_roof (qp ι).charted
    · apply NormalP.of_iso (asIso (G.meadowPerf ι))
      apply NormalP.perfection
      exact (NormalP.pt _).smooth (AffSpace.smooth_π ..)
    · have : IsDomain (baseAlg G.k) := inferInstanceAs (IsDomain G.k)
      have : IrreducibleSpace (pt G.k).Pt :=
        (ptHomeo (ptIso G.k).symm).surjective.irreducibleSpace (ptHomeo _).continuous
      have : IrreducibleSpace (G.unitFlat ι).Pt := AffSpace.irreducible ..
      have h := ((PerfectEquiv.of_isIso _ (G.meadowPerf ι)).comp
        (PerfectEquiv.proj G.p _)).isHomeomorph
      let e := (h.homeomorph _).symm
      exact (irreducibleSpace_def _).mp (e.surjective.irreducibleSpace e.continuous)

public lemma iris (R : Roster) [ChartDimAPI R.k] : IrisLaw R where
  eyes {X} hx := by
    have eq : spot (X := X) = ratPt := funext spot_point
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> rw [eq]
    · exact hx.ratPt_injective
    · exact hx.isClosed_ratPt
    · exact fun x => (hx.isClosed_singleton_iff x).mp
    · exact fun _ => hx.exists_ratPt

public lemma greenLaw (k : Type) [Field k] [ChartedAPI k] : GreenLaw k where
  zero _ := VHeight.verdant_zero
  pull vh hy _ a := by
    apply vh.pull_of_atlas
    obtain ⟨U,f,hf,s⟩ := hy.atlas
    have := hf.domain.qcSepScheme
    intro y
    obtain ⟨z,rfl⟩ := s y
    obtain ⟨_,x,c,p⟩ := IsScheme.exists_chart z
    refine ⟨_, ofPoint x ≫ f, c.etale.comp hf.etale, ?_⟩
    rw [← range_ptMap_ofPoint] at p
    obtain ⟨q,rfl⟩ := p
    exact ⟨q, ptMap_comp ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
