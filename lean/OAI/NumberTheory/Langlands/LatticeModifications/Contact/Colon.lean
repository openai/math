module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard
import OAI.NumberTheory.Langlands.ValuationFraction
import OAI.NumberTheory.Langlands.TeichMul

/-!
# Short tag precision

Paper 4, contact collar calculation. Compare with a neighbor already
matched at fairly deep order `s`. Through a further order `r` where
our tag still looks residual, the effective coordinate module (depth
`s` modulo tag and depth `s+r`) really uses ordinary residue vectors,
even though the total depth `s+r` may be much greater.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Contact

open ArithmeticGeometry.Langlands Langlands
open Tags

variable {p : ℕ} [Fact p.Prime]
    {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
    {s r : ℝ} {a : unitBall K}

lemma radius (p : ℕ) [Fact p.Prime] (s : ℝ) :
    pRad p (s / Real.log p) = Real.exp (-s) := by
  have hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  rw [pRad, Real.rpow_def_of_pos (by positivity), mul_neg,
    mul_div_cancel₀ _ (Real.log_pos hp).ne']

lemma depth_digits {x : WittVector p (unitBall K)} :
    x ∈ integralDepth p K s ↔ ∀ i, ‖x.digit i‖ ≤ Real.exp (-s) := by
  rw [Witt.mem_bracket]
  simp_rw [Deep, radius]

lemma depth_teich :
    WittVector.teichmuller p a ∈ integralDepth p K s ↔ ‖a‖ ≤ Real.exp (-s) := by
  rw [Witt.teichmuller_mem_bracket, Deep, radius]

lemma teich_dvd (ha : ‖a‖ = Real.exp (-s)) {x : WittVector p (unitBall K)}
    (h : x ∈ integralDepth p K s) : WittVector.teichmuller p a ∣ x := by
  choose f hf using fun i => unitBall.dvd_iff_norm_le.mpr
    (show ‖x.digit i‖ ≤ ‖a‖ from ha.symm ▸ depth_digits.mp h i)
  obtain ⟨y,e⟩ := WittVector.exists_digit (p := p) f
  exact ⟨y, WittVector.ext_digit (fun i => by rw [hf, WittVector.digit_teichmuller_mul, e])⟩

lemma teich_mul_depth (ha : ‖a‖ = Real.exp (-s)) {x : WittVector p (unitBall K)} :
    WittVector.teichmuller p a * x ∈ integralDepth p K (s+r) ↔
      x ∈ integralDepth p K r := by
  simp only [depth_digits, neg_add, Real.exp_add, WittVector.digit_teichmuller_mul]
  refine forall_congr' fun i => ?_
  rw [norm_mul, ha, mul_le_mul_iff_right₀ (Real.exp_pos _)]

lemma shallower {s t : ℝ} (h : s ≤ t) : integralDepth p K t ≤ integralDepth p K s :=
  Witt.bracket_anti <| div_le_div_of_nonneg_right h
    (Real.log_pos (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)).le

lemma tag_span {A : Type} [CommRing A] (J : Ideal A) {t x : A} :
    x ∈ J ⊔ Ideal.span {t} ↔ ∃ b, x-t*b ∈ J := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨b,by simpa⟩
  · rintro ⟨b,h⟩
    exact ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨b,rfl⟩,sub_add_cancel ..⟩

lemma tag_shift {t : Tag p K} (ha : ‖a‖ = Real.exp (-s)) (hr : 0 ≤ r)
    (x : WittVector p (unitBall K)) :
    WittVector.teichmuller p a * x ∈ integralDepth p K (s+r) ⊔ Ideal.span {t.α} ↔
      x ∈ integralDepth p K r ⊔ Ideal.span {t.α} := by
  rw [tag_span, tag_span]
  constructor
  · rintro ⟨b,h⟩
    have m : t.α * b ∈ integralDepth p K s := by
      have w := shallower (le_add_of_nonneg_right hr) h
      have v := Ideal.mul_mem_right x _ (depth_teich.mpr ha.le)
      simpa using sub_mem v w
    rw [← comap_depth, Ideal.mem_comap, map_mul, Ideal.unit_mul_mem_iff_mem _ t.unit,
      ← Ideal.mem_comap, comap_depth] at m
    obtain ⟨b,rfl⟩ := teich_dvd ha m
    rw [mul_left_comm, ← mul_sub, teich_mul_depth ha] at h
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨_,by rw [mul_left_comm, ← mul_sub, teich_mul_depth ha]; exact h⟩

lemma short_tag {t : Tag p K} (ht : t.α - p ∈ integralDepth p K r)
    (x : WittVector p (unitBall K)) :
    x ∈ integralDepth p K r ⊔ Ideal.span {t.α} ↔
      ‖WittVector.constantCoeff x‖ ≤ Real.exp (-r) := by
  rw [tag_span]
  have tr (b) := Ideal.mul_mem_right b _ ht
  simp_rw [sub_mul] at tr
  constructor
  · rintro ⟨b,h⟩
    have g : x-p*b ∈ integralDepth p K r := by simpa using add_mem h (tr b)
    have e := depth_digits.mp g 0
    rw [WittVector.digit_zero_eq] at e
    change ‖WittVector.constantCoeff (x-(p : WittVector p (unitBall K))*b)‖ ≤ _ at e
    rw [map_sub,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,sub_zero] at e
    exact e
  · intro h
    have d : (p : WittVector p (unitBall K)) ∣ x -
        WittVector.teichmuller p (WittVector.constantCoeff x) := by
      change _ ∣ x - WittVector.teichmuller p (x.coeff 0)
      simpa [WittVector.digit_zero_eq] using x.dvd_sub_sum 1
    obtain ⟨b,q⟩ := d
    have g : x-p*b ∈ integralDepth p K r := by
      rw [← q, sub_sub_cancel]; exact depth_teich.mpr h
    exact ⟨b,by simpa using sub_mem g (tr b)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Contact
