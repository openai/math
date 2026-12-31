module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Consort
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-! # Applying local comparison to matched lists -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open _root_.NumberField GlobalLanglandsGroup

namespace Consort

open Langlands

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {I L : Type} [Fintype I] [Fintype L] {ι : QpBar p ≃+* ℂ}
  [PeriodRings] [LocalWDData] [IsobarReciprocity]
  (s : Consort F ι I) (r : Consort F ι L) (v : InfinitePlace F)

lemma label (i : I) : Label (s.phi v i) (s.labels v i) := by
  have h := ((s.satake i).spec (s.geom i) (s.weight i)).angles (whereHT ι v)
  have e : ι.toRingHom.comp (whereHT ι v) = (archEmb v.Comp).comp (algebraMap F _) := by
    ext x
    simp [whereHT]
  rw [e, archWeightsOf_comp _ _ _ (isometry_archEmb _)] at h
  simpa [Label, phi, labels] using h

variable [GeoAPI]

lemma phi_dim (i : I) : (s.phi v i).dim = (s.X i).dim := by
  rw [← (s.label v i).card]
  exact (s.geom i).ht_card _

lemma regular_of : s.Regular r v := by
  intro i j
  exact ⟨(s.label v i).unit.mul (r.label v j).unit.dual, by
    simpa [s.phi_dim, r.phi_dim] using mul_pos (s.dim i) (r.dim j)⟩

variable {lo : ℝ} {k : ℕ}

private def choir (h : s.Fits v lo k) : Choir v.Comp k ⌈lo⌉ I where
  P := s.phi v
  m := s.labels v
  x := s.x
  label := s.label v
  dim i := by rw [s.phi_dim]; exact s.dim i
  fits i a ha := by
    obtain ⟨lb,ub⟩ := h i a ha
    refine ⟨Int.ceil_le.mpr lb, ?_⟩
    exact_mod_cast ub.trans (add_le_add (Int.le_ceil _) le_rfl)
  nonneg := s.nonneg
  prob := s.prob

private lemma choir_profile (h : s.Fits v lo k) :
    (s.choir v h).profile = s.profile v := by
  funext a
  simp [Choir.profile, Choir.rate, profile, rate, choir, s.phi_dim]

open Classical in
private lemma choir_signature (h : s.Fits v lo k) :
    (s.choir v h).signature = if v.IsReal then s.signature v else 0 := by
  have e : absDegree v.Comp = 1 ↔ v.IsReal := by simp [v.absDegree_comp, InfinitePlace.mult]
  simp only [Choir.signature, Choir.rate, choir, s.phi_dim, stamp, e]
  split
  next hv =>
    apply Finset.sum_congr rfl
    intro i _
    rw [((s.satake i).spec (s.geom i) (s.weight i)).signs v hv]
    simp [jTraceOf, hv, rate, phi]
  · simp

lemma bound_of (k : ℕ) : s.Bound r v k := by
  rintro ⟨_,h,h'⟩ hs C hc
  apply (s.choir v h).estimate (r.choir v h')
  · rw [choir_signature, choir_signature]
    split
    · exact hs ‹_›
    · rfl
  · rwa [choir_profile, choir_profile]

end Consort
end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells
