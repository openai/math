module

public import OAI.NumberTheory.Langlands.CliffAltitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.SoundLease
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact

/-!
# Peak mass and anchoring

A normalization as in peak mass (nonnegative aperture coordinate)
extends to negative aperture by homogeneity. It also assures sites
exist. No evenness is needed in this argument (but of course
existence of **paid** ledgers with this normalization may need it).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall ClockData Filter Topology

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

open PeakWidth


lemma ClockData.PeakWidth.raw_homogeneous
    (w : c.Panel → ℝ) (t : ℝ) (z : c.PeakWidth) :
    raw w (t • z) = t ^ (2 * c.totalDim) * raw w z := by
  simp [raw,c.contact_smul]

lemma ClockData.PeakWidth.raw_exists_ne_zero
    (w : c.Panel → ℝ) (hw : ∀ i, w i ≠ 0) :
    ∃ z : c.PeakWidth, raw w z ≠ 0 := by
  let x : c.Jump → ℝ
    | ⟨.inl _,_⟩ => -1/2
    | ⟨.inr _,j⟩ => if (j:ℕ)=0 then 0 else 1
  have e : c.signed (c.span x) = 1 := by
    funext i
    cases i
    · rw [signed_inl, span_inl]
      change -(-1/2 + -1/2 : ℝ) = 1
      norm_num
    · rw [signed_inr, span_inr]
      exact sub_zero _
  have v : c.volume (1 : c.Panel → ℝ) ≠ 0 := by
    unfold volume
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact div_ne_zero (pow_ne_zero _ one_ne_zero) (by positivity)
  have h : c.contactRed w 1 0 ≠ 0 := by
    rw [c.contactRed_zero]
    refine mul_ne_zero (div_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (by positivity)) v
    exact fun i _ => pow_ne_zero _ (inv_ne_zero (hw i))
  have ev : ∀ᶠ j in 𝓝[>] (0 : ℝ), c.contactRed w 1 j ≠ 0 :=
    (c.tendsto_contactRed tendsto_const_nhds tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds) hw).eventually (eventually_ne_nhds h)
  obtain ⟨j,hj,hj'⟩ := (ev.and self_mem_nhdsWithin).exists
  refine ⟨mk x j 0 0, ?_⟩
  rw [raw,total_mk,ap_mk,e,contact]
  exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hj')) hj

namespace Wall.Bunker.Estate.Sound

variable {R : Roster} {S : Shape R} {B : Bunker S}
  {D : B.Ledger} {E : B.Estate c.PeakPigment}
  (s : E.Sound) (p : D.Paid) (w : c.Panel → ℝ)
include s p

lemma gross_raw
    (dim : B.dim = 2 * c.totalDim)
    (h : ∀ (i) (z : c.PeakWidth), 0 ≤ ap z → (D.crop i).gross (E.L i z) = raw w z)
    (z : c.PeakWidth) :
    (E.orchard D).gross z = raw w z := by
  obtain ⟨i⟩ := s.inhabited
  have yes y (hy : 0 ≤ ap y) := (s.gross p i y).trans (h i y hy)
  rcases le_total 0 (ap z) with g|g
  · exact yes z g
  have g' := yes ((-1 : ℝ) • z) (by simpa)
  change (E.orchard D).dim = _ at dim
  rw [s.gross_smul p,dim,raw_homogeneous] at g'
  exact mul_left_cancel₀ (by simp) g'

lemma anchored
    (h : ∀ z, (E.orchard D).gross z = raw w z) (hw : ∀ i, w i ≠ 0) :
    Nonempty B.Site := by
  obtain ⟨i⟩ := s.inhabited
  obtain ⟨z,hz⟩ := raw_exists_ne_zero w hw
  rw [← h,s.gross p i] at hz
  cases isEmpty_or_nonempty (D.crop i).ι
  · simp [Farm.Crop.gross] at hz
  · rename_i j
    obtain ⟨x,_⟩ := s.toPolicy.realize i ((D.crop i).row j.some)
    exact ⟨x⟩

end Wall.Bunker.Estate.Sound

end OAI.NumberTheory.Langlands.LatticeModifications
