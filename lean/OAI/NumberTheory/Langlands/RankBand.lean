module

public import OAI.NumberTheory.Langlands.Price.Rank
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.MassBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Rank comparison on bands -/

public section

namespace OAI.NumberTheory.Langlands
open CategoryTheory Limits

variable {C : TriCat.{0}} {X Y Z : C} {a b p q : ℝ}

namespace Cuts

lemma Ge.weaken {P : Cuts C} (h : P.Ge a X) (ha : b ≤ a) : P.Ge b X :=
  fun _ hr => h (hr.trans_le ha)

lemma Icc.widen {P : Cuts C} (h : P.Icc a b X) (ha : p ≤ a) (hb : b ≤ q) : P.Icc p q X :=
  ⟨h.1.weaken ha, P.low_mono h.2 hb⟩

variable (P : Cuts C)

lemma ge_right (t : C.ext X Y Z) (hy : P.Ge a Y) (hx : P.Ge p X) (h : a ≤ p+1) :
    P.Ge a Z := by
  obtain ⟨_, s⟩ := C.exists_susp X
  refine P.ge_ext (t.rot s) hy ?_
  intro r hr
  rw [← sub_add_cancel r 1, P.high_susp s]
  exact hx (by linarith)

end Cuts

namespace Price

open Real

variable (P : Price C)

lemma factor_band (f : X ⟶ Y)
    (hx : P.Ge a X) (hy : P.Low b Y) (ha : a ≤ p+1) (hb : p ≤ b) :
    ∃ (K I G : C) (i : K ⟶ X) (e : X ⟶ I) (j : I ⟶ Y) (q : Y ⟶ G),
      e ≫ j = f ∧ C.tri i e ∧ C.tri j q ∧
      P.High p K ∧ P.Low (p+1) G ∧ P.r p I = P.rk p f ∧ P.Icc a b I := by
  obtain ⟨I,e,j,rfl,⟨K,i,t,h⟩,G,q,u,l⟩ := P.factor p f
  exact ⟨K,I,G,i,e,j,q,rfl,t,u,h,l,
    (P.rk_epi_mono (P.rk_epi_of_high t h) (P.rk_mono_of_low u l)).symm,
    P.ge_right t.ext hx (P.high_ge h) ha, P.low_left u.ext hy l (by linarith)⟩

lemma turnIm_le_mass_abs (p : ℝ) (X : C) :
    |turnIm p (P.Z X)| ≤ P.mass X :=
  (abs_turnIm_le ..).trans (P.norm_Z_le_mass X)

lemma r_le_mass_any (p : ℝ) (X : C) : P.r p X ≤ P.mass X :=
  (le_abs_self _).trans ((P.turnIm_le_mass_abs ..).trans (P.mass_piece_le ..))

lemma rk_mass_middle (p : ℝ) (f : X ⟶ Y) (g : Y ⟶ Z) : P.rk p (f ≫ g) ≤ P.mass Y :=
  (P.rk_comp_le_left ..).trans ((P.rk_le_target ..).trans (P.r_le_mass_any ..))

lemma margin_mass_le {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (h : P.Icc (p+δ) (p+1-δ) X) :
    δ * P.mass X ≤ turnIm p (P.Z X) := by
  let d := (1-δ)/2
  have hp : 0 < d := by unfold d; linarith
  have hq : d < 1/2 := by unfold d; linarith
  have hcos : δ ≤ cos (π*d) := by
    have w : π*d ≤ π/2 := by nlinarith [pi_pos]
    convert one_sub_mul_le_cos (by positivity : 0 ≤ π*d) w using 1
    unfold d; field_simp; ring
  rw [← turnRe_add_half]
  refine (mul_le_mul_of_nonneg_right hcos (P.mass_nonneg X)).trans
    (P.cos_mul_mass_le_narrow hp hq ?_)
  exact ⟨h.1 (by unfold d; linarith), P.low_mono h.2 (by unfold d; linarith)⟩

lemma mass_le_r_margin {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (h : P.Icc (p+δ) (p+1-δ) X) :
    P.mass X ≤ δ⁻¹ * P.r p X := by
  rw [P.r_of_icc (h.widen (by linarith : p ≤ _) (by linarith))]
  exact (le_inv_mul_iff₀ hd).mpr (P.margin_mass_le hd hd' h)

lemma mass_le_r16 (h : P.Icc (p+1/16) (p+1-1/16) X) :
    P.mass X ≤ 16 * P.r p X := by
  simpa using P.mass_le_r_margin (by norm_num) (by norm_num) h

/-- Transfer an image-rank bound by factoring through a narrow object. -/
lemma change_rk16 (f : X ⟶ Y)
    (hx : P.Ge (p+1/16) X) (hy : P.Low (p+1-1/16) Y)
    (Q : Price C) {L : ℝ} (hl : 0 ≤ L) (h : ∀ I, Q.mass I ≤ L * P.mass I) (q : ℝ) :
    Q.rk q f ≤ L * (16 * P.rk p f) := by
  obtain ⟨_,I,_,_,_,_,_,rfl,_,_,_,_,e,v⟩ := P.factor_band f hx hy
    (by linarith : _ ≤ p+1) (by linarith)
  rw [← e]
  exact le_trans (Q.rk_mass_middle ..)
    ((h I).trans (mul_le_mul_of_nonneg_left (P.mass_le_r16 v) hl))

lemma turnIm_end_le {a b : ℝ} (h : P.Icc a b X) (hw : b < a+1) :
    |turnIm b (P.Z X)| ≤ 4 * (b-a) * P.mass X := by
  by_cases h0 : IsZero X
  · rw [P.mass_of_isZero h0, P.Z_zero h0, turnIm_zero, abs_zero, mul_zero]
  obtain ⟨t,⟨ht,ht'⟩,_,e⟩ := P.sector_closed hw h h0
  rw [e.eq, turnIm_ofReal_mul, turnIm_ray, abs_mul, abs_norm, mul_comm]
  have hab : 0 ≤ b-a := by linarith
  apply mul_le_mul _ (P.norm_Z_le_mass X) (by positivity) (by positivity)
  apply abs_sin_le_abs.trans
  rw [abs_mul, abs_of_pos pi_pos]
  exact mul_le_mul pi_le_four (abs_le.mpr ⟨by linarith, by linarith⟩)
    (by positivity) (by norm_num)

end Price
end OAI.NumberTheory.Langlands
