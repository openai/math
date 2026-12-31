module

public import OAI.NumberTheory.Langlands.SliceHaar
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveContact.FieldWave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
import OAI.NumberTheory.Langlands.SliceCoeff
import OAI.NumberTheory.Langlands.SliceAscend
import OAI.NumberTheory.Langlands.WeilDegree.DegHaar
import OAI.NumberTheory.Langlands.RatWeil
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
import OAI.NumberTheory.Langlands.LFieldCountable
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.SubBasic
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.PlacesRational

/-! Assembling the slice formulas. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem SliceHaar.of_artin
    [StabProjection K] [ArtinContact K] [ContactMarginal K] : SliceHaar K := by
  refine slices_of_rat ?_ (fun {v} P j => ?_)
  · intro U W _ _ _ _ _ _ _ _ _ _ _ _ _ _ f ho hf e he k
    exact hf.degHaar_map ho.isOpen_range e he k
  · refine P.rational_haar j ?_ (fun E F => ⟨E ⊔ F, le_sup_left, le_sup_right⟩) ?_
    · intro a b h
      apply AlgEquiv.ext
      intro x
      obtain ⟨F,y,rfl⟩ := GField.exists_emb x
      rw [← F.emb_proj, ← F.emb_proj, h]
    · intro F
      have h : (P.pt.place F.base).restrict (algebraMap ℚ F) = v :=
        (P.pt.restrict_rational _).trans P.place
      obtain ⟨w,hw,hr⟩ : ∃ w : FinPlace F, P.pt.place F.base = w ∧ w.p = v.p := by
        generalize he : P.pt.place F.base = u at h
        cases u with
        | finite w =>
          exact ⟨w,rfl, (w.p_restrict (algebraMap ℚ F)).symm.trans
            (congrArg _ (Place.finite.inj h))⟩
        | infinite _ => simp at h
      rw [ArtinContact.prime _ _ w hw]
      let n := ((j : ℕ) : ℤ)
      refine ⟨ENNReal.ofReal (logPrime w.p * min 1 (Real.exp (n * logPrime w.p)) / w.ramIdx ℚ),
        fun y => ?_⟩
      have hz : (Multiplicative.ofAdd (primeTimeK (v,j)), y) = w.pitchPoint n y := by
        simp [FinPlace.pitchPoint,primeTimeK,hr,FinPlace.logNorm,FinPlace.q_rat,n,logPrime]
      rw [hz,FinPlace.primeLambda_singleton]
      dsimp only
      intro hp
      have hg := ((w.pitchWeight_pos).mp (ENNReal.ofReal_pos.mp hp)).1
      rw [w.pitchWeight_of_ne hg (by dsimp [n]; positivity)]

theorem SliceLaw.of_wave
    [Wave K] [Wave.Laws K] [FieldWaveContact K] [ContactMarginal K] [SliceNorm K] : SliceLaw K where
  coeff P := slice_coeff ((Wave.Laws.basic).sub _)
    FieldWaveContact.lambda_eq_sum P

end OAI.NumberTheory.Langlands.FundamentalCurve
