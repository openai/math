module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Prism
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Swell
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Tight
import OAI.GroupTheory.Langlands.FejerExist

/-!
# Smooth probabilities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open GroupTheory.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


lemma mean_chord (u : Pulse) (f : Frame L) :
    mean (chord u f) = (∫ x, u x) * mean f := by
  rw [← mean_total,chord_total,map_smul,smul_eq_mul]

lemma soothe {U : Set ℝ} (hU : U ∈ 𝓝 0) :
    ∃ u : Pulse, Smooth u ∧ Sunny u ∧ (∫ x, u x) = 1 ∧ support (⇑u) ⊆ U := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨u,hu,hp,h1,h⟩ := hill (half_pos hr) (half_lt_self hr)
  let c := ∫ x, pale u x
  have hc : 0 < c :=
    integral_pos_of_integrable_nonneg_nonzero (x := 0)
      (Complex.continuous_re.comp hu.continuous) (pale_signal _).integrable hp.pos
      (by rw [pale_apply,h1 _ (by simpa using (half_pos hr).le),Complex.one_re]; exact one_ne_zero)
  refine ⟨_,hu.smul c⁻¹,hp.smul (by positivity),?_,?_⟩
  · have e : (∫ x, u x) = c := by simp [c,←integral_complex_ofReal,hp.lift]
    simp only [coe_real_smul,Pi.smul_apply,integral_const_mul,e,Complex.real_smul,
      ← Complex.ofReal_mul,inv_mul_cancel₀ hc.ne',Complex.ofReal_one]
  · intro x hx
    exact hr' (by simpa using h x (fun e => hx (by simp [e])))

lemma fine_dew : FindsDew (Fine (L := L)) := by
  intro U hU V hV δ hδ
  have hU' : ofAdd ⁻¹' U ∩ Icc (-1:ℝ) 1 ∈ 𝓝 0 :=
    inter_mem (show ofAdd ⁻¹' U ∈ 𝓝 0 from hU) (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨u,hu,hp,hm,h⟩ := soothe hU'
  obtain ⟨c,hc,hc'⟩ := u.signal.bdd_pos
  have he := mul_pos hc L.pos
  obtain ⟨k,hk⟩ := exists_fejer_off hV (div_pos hδ he)
  have hs := hp.chord (sunny_prism k)
  refine ⟨_,Fine.chord (trig_prism k) hu,⟨hs,?_⟩,?_,?_⟩
  · rw [←Complex.ofReal_inj,← hs.mean_eq,mean_chord,hm,mean_prism,one_mul,Complex.ofReal_one]
  · intro y hy
    exact ⟨(h (show u y.1.toAdd ≠ 0 from fun e => hy (by rw [chord_apply,e,zero_mul]))).2,
      mem_univ _⟩
  · rintro ⟨x,y⟩ hy
    rw [chord_apply,norm_mul]
    change ‖u x.toAdd‖ * ‖prism k y‖ ≤ δ
    by_cases hx : u x.toAdd = 0
    · simpa [hx] using hδ.le
    induction y using Lab.byAdmission with
    | no z hz => simpa [prism_blank k hz] using hδ.le
    | yes a =>
      have ha := hk _ (fun e => hy ⟨(h hx).1,a,e,rfl⟩)
      rw [prism_coe, Complex.norm_of_nonneg (mul_nonneg L.pos.le (k.nonneg _))]
      refine (mul_le_mul_of_nonneg_right (hc' _) (mul_nonneg L.pos.le (k.nonneg _))).trans ?_
      rw [←mul_assoc]
      exact (le_div_iff₀' he).mp ha

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
