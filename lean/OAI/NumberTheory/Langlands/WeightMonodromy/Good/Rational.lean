module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Input
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FRep.Res
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.IsContinuous.Rational
import OAI.NumberTheory.Langlands.FRep.IsContinuous.StableBasis
import OAI.NumberTheory.Langlands.FRep.GeoInductionBasic
import OAI.NumberTheory.Langlands.FRep.Semisimple
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.NumberTheory.Langlands.FRep.Frobenius

/-!
# Embedding in integral ℚ-case inputs

For a simple effective geometric X, take induction to ℚ and sum
coefficient conjugates, then choose a stable lattice.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Good

open ArithmeticGeometry.Langlands

open FRep Filter

/-- Stable lattice, in matrix form. -/
private theorem lattice {p : ℕ} [Fact p.Prime] (Y : FRep ℚ_[p] (AbsGal ℚ)) (hY : Y.IsContinuous) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (M : ZpMatRep p (AbsGal ℚ) ι),
      M.qpRep.Iso Y := by
  obtain ⟨b,h⟩ := hY.exists_stable_basis (Module.finBasis _ Y)
  obtain ⟨M,hM⟩ := Matrix.exists_hom_lift (Y.toMatrix b) (algebraMap ℤ_[p] ℚ_[p])
    (fun _ _ => Subtype.ext) (fun g i j => ⟨⟨_,h g i j⟩,rfl⟩)
  exact ⟨_,inferInstance,inferInstance,M, by
    unfold ZpMatRep.qpRep ZpMatRep.qp
    rw [hM]
    exact (Y.iso_ofMatrix b).symm⟩

variable [PeriodRings] [GeoAPI] {p : ℕ} [Fact p.Prime]

private theorem conjugate_sum {Z : FRep (QpBar p) (AbsGal ℚ)}
    (hg : Z.Geometric) (he : Z.Effective) (hs : Z.Semisimple) (hd : 0 < Z.dim) :
    ∃ W : Interp.Input p, W.ρ.barRep.Semisimple ∧ Z.Embeds W.ρ.barRep := by
  classical
  obtain ⟨Y,hY,I,hI,σ,⟨i,hi⟩,e₁⟩ := hg.isContinuous.exists_rational ℚ_[p]
  obtain ⟨ι,hfin,hdec,M,e₂⟩ := lattice Y hY
  let A (j : I) := Z.map (σ j).toRingHom
  have e : M.barRep.Iso (pi A) := M.baseChange_qpRep_iso.symm.trans ((e₂.map _).trans e₁)
  have e' : Z.Iso (A i) := by
    have : (σ i).toRingHom = RingHom.id _ := by rw [hi]; ext x; rfl
    unfold A
    rw [this]
    exact Z.map_id.symm
  have m : Z.Embeds M.barRep :=
    e'.embeds.trans ((show (A i).Embeds (pi A) from ⟨_,single_injective A i⟩).trans e.symm.embeds)
  have gg j : (A j).Geometric := hg.map (σ j)
  have g : M.barRep.Geometric := e.geometric_iff.mpr (geometric_pi_iff.mpr gg)
  have ef : M.barRep.Effective := by
    let _ := Fintype.ofFinite I
    intro τ
    rw [e.ht,ht_pi gg]
    intro a ha
    obtain ⟨j,-,hj⟩ := Multiset.mem_sum.mp ha
    have : (A j).ht τ = Z.ht τ := by
      have := hg.ht_map (σ j) τ
      rwa [Subsingleton.elim ((σ j).toRingHom.comp τ) τ] at this
    exact he τ a (this ▸ hj)
  have : Nonempty ι := Fintype.card_pos_iff.mp (by
    have hd' : 0 < Module.finrank (QpBar p) (ι → QpBar p) := hd.trans_le m.dim_le
    simpa using hd')
  let W : Interp.Input p :=
    { ι
      ρ := M
      geom := g
      eff := ef
      good := {q | M.barRep.Good (FinPlace.ratEquiv.symm q)}
      cofinite := FinPlace.ratEquiv.symm.injective.tendsto_cofinite g.eventually_good
      good_place := fun h => h }
  exact ⟨W,e.semisimple.mpr ((semisimple_pi _).mpr fun j => hs.map _),m⟩

public theorem rational [IndGeomAPI]
    {F : Type} [Field F] [NumberField F] {X : FRep (QpBar p) (AbsGal F)}
    (hg : X.Geometric) (he : X.Effective) (hs : X.Semisimple) (hd : 0 < X.dim)
    (f : ClosureHom ℚ F) :
    ∃ W : Interp.Input p, W.ρ.barRep.Semisimple ∧ X.Embeds (W.ρ.barRep.galRes f) := by
  have e : X.Embeds ((X.galInd f).galRes f) :=
    X.embeds_ind_comp (f.injective_galMap f.finite)
  obtain ⟨W,hW,m⟩ := conjugate_sum (hg.galInd f) ((hg.effective_galInd_iff f).mpr he)
    (hs.ind _) (hd.trans_le e.dim_le)
  exact ⟨W,hW,e.trans (m.comp _)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Good
