module

public import OAI.NumberTheory.Langlands.FreqInd
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.SubBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.SpectralTime
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.IsSpectral
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.PoleTrace
import OAI.NumberTheory.Langlands.CylExtend
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.FRep.InductionClass
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.Class.Terms

/-!
# Field subgroup normalization
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open RepresentationTheory.Langlands

open TimeGroup _root_.MeasureTheory
open scoped ContDiff

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] (H : OpenSubgroup K)

private lemma char_ind (X : URep.Class (TimeGroup H))
    [Fintype (TimeGroup K ⧸ (incl H).toMonoidHom.range)]
    (s : CosetSection (incl H).toMonoidHom)
    (h : ℝ → ℂ) :
    (fun z : TimeGroup K ↦ h z.1.toAdd * (X.ind (incl H)).char z) =
      ∑ i, (fun z ↦ extend H (fun w ↦ h w.1.toAdd * X.char w)
        ((s i)⁻¹ * z * ((s i)⁻¹)⁻¹)) := by
  classical
  have hg := goodInd_incl H
  let := hg.finiteIndex
  funext z
  rw [← URep.Class.char_toClass, X.toClass_ind hg,
    FRep.Class.char_ind _ hg.injective s, Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inv_inv, mul_assoc]
  split
  · rename_i hi
    have he : incl H (s.cocycle z i) = (s i)⁻¹ * (z * s i) := by
      rw [eq_inv_mul_iff_mul_eq]
      simpa only [hi] using! s.mul_cocycle z i
    have ht : (s.cocycle z i).1 = z.1 := by
      rw [← incl_fst H, he, Prod.fst_mul, Prod.fst_inv, Prod.fst_mul, mul_comm z.1, inv_mul_cancel_left]
    rw [← he, extend_incl, ht, URep.Class.char_toClass]
  · rename_i hi
    rw [mul_zero, extend_eq_zero]
    rw [← mem_range_incl]
    rintro ⟨x, hx⟩
    apply hi
    rw [← s.mk_mul_apply]
    calc
      _ = (s i : TimeGroup K ⧸ (incl H).toMonoidHom.range) :=
        ((coset_eq_iff _).mpr ⟨x, eq_inv_mul_iff_mul_eq.mp hx⟩).symm
      _ = i := s.mk_apply i

variable [T2Space K] [MeasurableSpace K] [Wave K]

public lemma L_char_ind (b : Basic (L K) (omega K)) (X : URep.Class (TimeGroup H))
    {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    L K (fun z ↦ h z.1.toAdd * (X.ind (incl H)).char z) =
      Lsub H (fun z ↦ h z.1.toAdd * X.char z) := by
  let := (goodInd_incl H).finiteIndex
  let := Fintype.ofFinite (TimeGroup K ⧸ (incl H).toMonoidHom.range)
  have hf : CylTest (extend H (fun z ↦ h z.1.toAdd * X.char z)) := by
    apply CylTest.extend
    exact (cylTest_of_time hd hc).mul_right X.urep.cylSmooth_char
  rw [char_ind H X default h, b.sum]
  · simp_rw [b.central _ hf]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Lsub, nsmul_eq_mul,
      ← index_range_incl]
    rfl
  · exact fun i _ ↦ (hf.comp_mul_right _).comp_mul_left _

public lemma TimeSpectral.sub (s : TimeSpectral (L K) freqTime)
    (b : Basic (L K) (omega K)) :
    TimeSpectral (Lsub H) (freqSub H) where
  bound X := by rw [← freqTime_ind]; exact s.bound _
  formula X h hd hc := by
    rw [← L_char_ind H b X hd hc, s.formula _ hd hc, poleTerm_ind, freqTime_ind]

omit [IsTopologicalGroup K] [CompactSpace K] [T2Space K] in
private lemma spectral_aux (s : TimeSpectral (Lsub H) (freqSub H)) :
    Spectral (Lsub H) (freqRestricted H) where
  bound ρ := by rw [← freqSub_snd]; exact s.bound _
  formula ρ h hd hc := by
    classical
    have he := s.formula (ρ.val.comp (.snd _ _)) hd hc
    rw [poleTerm_comp_snd, freqSub_snd, URep.Class.mult_val] at he
    simp only [URep.Class.char_comp] at he
    rw [homDim_triv]
    exact he

variable [BorelSpace K]

public theorem Laws.fieldLaws [Laws K] : FieldLaws K := by
  have b := Laws.basic (K := K)
  have t : TimeSpectral (L K) freqTime := Laws.spectral.time b
  exact {
    time := t
    basic_sub := fun H ↦ b.sub H
    time_sub := fun H ↦ t.sub H b
    spectral_sub := fun H ↦ spectral_aux H (t.sub H b)
    noDiffusion_sub := fun H ↦ NoDiffusion.sub H
    isSpectral := t.isSpectral b
    isSpectral_sub := fun H ↦ (t.sub H b).isSpectral (b.sub H)
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
