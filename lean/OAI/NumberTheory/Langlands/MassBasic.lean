module

public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.PriceRay
import all OAI.NumberTheory.Langlands.Price.MassDef
import OAI.Analysis.Langlands.Variation

/-!
# Basic properties of mass

Finiteness, additivity across cuts, and the secant bound in a narrow band.
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped ZeroObject Real ENNReal

variable {C : TriCat} (P : Price C) {A B X Y : C} {p d : ℝ}

lemma Cuts.Ioc.lower {Q : Cuts C} {a b : ℝ} (h : Q.Ioc a b X) (p : ℝ) :
    Q.Ioc a b (Q.lower p X) :=
  ⟨(Q.cut p X).high_B h.1, ((Q.cut p X).low_of_low h.2).2⟩

lemma Cuts.Ioc.upper {Q : Cuts C} {a b : ℝ} (h : Q.Ioc a b X) (p : ℝ) :
    Q.Ioc a b (Q.upper p X) :=
  ⟨((Q.cut p X).high_of_high h.1).1, (Q.cut p X).low_A h.2⟩

lemma Cuts.induction_centered (Q : Cuts C) {motive : C → Prop} (hd : 0 < d)
    (small : ∀ p X, Q.Ioc (p - d) (p + d) X → motive X)
    (step : ∀ p A X B, Q.IsCut p A X B → motive A → motive B → motive X)
    (X : C) : motive X := by
  refine Q.induction (R := motive) hd ?_ step X
  intro x y Y _ hw h
  exact small x Y ⟨Q.high_mono h.1 (by linarith), Q.low_mono h.2 hw⟩

namespace Price

open Analysis.Langlands

private noncomputable def emass (X : C) : ℝ≥0∞ :=
  eVariationOn (fun t => P.Z (P.lower t X)) Set.univ

private lemma mass_eq (X : C) : P.mass X = (P.emass X).toReal := rfl

lemma mass_nonneg (X : C) : 0 ≤ P.mass X := by rw [P.mass_eq]; exact ENNReal.toReal_nonneg

private lemma Z_lower_high (h : P.High p X) : P.Z (P.lower p X) = 0 :=
  P.Z_zero (P.lower_zero h)

private lemma Z_lower_low (h : P.Low p X) : P.Z (P.lower p X) = P.Z X := by
  rw [P.add (P.cut p X).ext, P.Z_zero (P.upper_zero h), zero_add]

private lemma emass_split (h : P.IsCut p A X B) : P.emass X = P.emass A + P.emass B := by
  apply Variation.split p
  · intro t ht
    rw [P.Z_lower_high (P.high_mono h.1 ht), P.Z_lower_high h.1]
  · intro t ht
    rw [P.Z_lower_low (P.low_mono h.2.1 ht), P.Z_lower_low h.2.1]
  · intro t
    exact P.add (h.map_lower t).ext

private lemma sector_narrow (hd : 0 < d) (hd' : d < 1 / 2)
    (h : P.Ioc (p - d) (p + d) X) :
    ∃ u, OnRay u (P.Z X) ∧ |u - p| ≤ d := by
  by_cases hz : IsZero X
  · rw [P.Z_zero hz]
    exact ⟨p, onRay_zero _, by simpa only [sub_self, abs_zero] using hd.le⟩
  obtain ⟨u, ⟨hu, hu'⟩, -, hr⟩ := P.sector (by linarith) (by linarith) h.1 h.2 hz
  exact ⟨u, hr, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma emass_narrow (hd : 0 < d) (hd' : d < 1 / 2)
    (h : P.Ioc (p - d) (p + d) X) :
    0 ≤ turnRe p (P.Z X) / Real.cos (π * d) ∧
    P.emass X ≤ ENNReal.ofReal (turnRe p (P.Z X) / Real.cos (π * d)) := by
  have hc := cos_pi_mul_pos (by rwa [abs_of_pos hd] : |d| < 1 / 2)
  have bound {Y : C} (hy : P.Ioc (p - d) (p + d) Y) :
      ‖P.Z Y‖ ≤ turnRe p (P.Z Y) / Real.cos (π * d) := by
    obtain ⟨_, hr, hu⟩ := P.sector_narrow hd hd' hy
    exact (le_div_iff₀' hc).mpr (hr.le_turnRe hu (by linarith))
  have nonneg {Y : C} (hy : P.Ioc (p - d) (p + d) Y) :=
    (norm_nonneg _).trans (bound hy)
  refine ⟨nonneg h, Variation.upper (fun t => turnRe p (P.Z (P.lower t X)) / Real.cos (π * d))
    ?_ ?_ ?_⟩
  · intro a b hab
    rw [dist_eq_norm, ← sub_div, ← turnRe_sub, P.add (P.cut_lower hab X).ext,
      add_sub_cancel_right]
    exact bound ((h.upper _).lower _)
  · exact fun t => nonneg (h.lower t)
  · intro t
    rw [P.add (P.cut t X).ext, turnRe_add, add_div]
    exact le_add_of_nonneg_left (nonneg (h.upper t))

private lemma finite (X : C) : P.emass X ≠ ∞ := by
  revert X
  refine P.induction_centered (by norm_num : (0 : ℝ) < 1 / 4) ?_ ?_
  · intro p Y h
    exact ((P.emass_narrow (by norm_num) (by norm_num) h).2.trans_lt ENNReal.ofReal_lt_top).ne
  · intro p A Y B h ha hb
    rw [P.emass_split h]
    exact ENNReal.add_ne_top.mpr ⟨ha, hb⟩

lemma cos_mul_mass_le_narrow (hd : 0 < d) (hd' : d < 1 / 2)
    (h : P.Ioc (p - d) (p + d) X) :
    Real.cos (π * d) * P.mass X ≤ turnRe p (P.Z X) := by
  obtain ⟨hn, hle⟩ := P.emass_narrow hd hd' h
  have hc := cos_pi_mul_pos (by rwa [abs_of_pos hd] : |d| < 1 / 2)
  rw [← le_div_iff₀' hc, P.mass_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal hn)

lemma mass_split (h : P.IsCut p A X B) : P.mass X = P.mass A + P.mass B := by
  rw [P.mass_eq, P.emass_split h, ENNReal.toReal_add (P.finite _) (P.finite _)]
  rfl

lemma mass_cut (p : ℝ) (X : C) :
    P.mass X = P.mass (P.upper p X) + P.mass (P.lower p X) :=
  P.mass_split (P.cut p X)

lemma mass_lower_le (p : ℝ) (X : C) : P.mass (P.lower p X) ≤ P.mass X := by
  rw [P.mass_cut p X]
  exact le_add_of_nonneg_left (P.mass_nonneg _)

lemma mass_upper_le (p : ℝ) (X : C) : P.mass (P.upper p X) ≤ P.mass X := by
  rw [P.mass_cut p X]
  exact le_add_of_nonneg_right (P.mass_nonneg _)

lemma mass_piece_le (a b : ℝ) (X : C) : P.mass (P.piece a b X) ≤ P.mass X :=
  (P.mass_lower_le ..).trans (P.mass_upper_le ..)

lemma mass_piece {a b : ℝ} (hab : a ≤ b) (X : C) :
    P.mass (P.piece a b X) = P.mass (P.lower b X) - P.mass (P.lower a X) :=
  eq_sub_of_add_eq (P.mass_split (P.cut_lower hab X)).symm

lemma monotone_mass_lower (X : C) : Monotone (fun p => P.mass (P.lower p X)) := by
  intro a b hab
  rw [← sub_nonneg, ← P.mass_piece hab]
  exact P.mass_nonneg _

lemma mass_upper (p : ℝ) (X : C) :
    P.mass (P.upper p X) = P.mass X - P.mass (P.lower p X) :=
  eq_sub_of_add_eq (P.mass_cut p X).symm

lemma antitone_mass_upper (X : C) : Antitone (fun p => P.mass (P.upper p X)) := by
  intro a b hab
  dsimp only
  rw [P.mass_upper, P.mass_upper]
  exact sub_le_sub_left (P.monotone_mass_lower X hab) _

lemma norm_Z_le_mass (X : C) : ‖P.Z X‖ ≤ P.mass X := by
  obtain ⟨a, b, ha, hb⟩ := P.bounded X
  have hf : BoundedVariationOn (fun t => P.Z (P.lower t X)) Set.univ := P.finite X
  have h := hf.dist_le (Set.mem_univ b) (Set.mem_univ a)
  rw [P.Z_lower_high ha, P.Z_lower_low hb, dist_zero_right] at h
  exact h

lemma mass_of_isZero (h : IsZero X) : P.mass X = 0 := by
  have hz (t : ℝ) : P.Z (P.lower t X) = 0 := P.Z_lower_high (P.high_zero _ h)
  have : P.emass X = 0 := (eVariationOn.eq_zero_iff _).2
    (fun _ _ _ _ => by rw [hz, hz, edist_self])
  rw [P.mass_eq, this, ENNReal.toReal_zero]

@[simp] lemma mass_zero : P.mass 0 = 0 := P.mass_of_isZero (isZero_zero _)

lemma mass_eq_zero_iff : P.mass X = 0 ↔ IsZero X := by
  refine ⟨?_, P.mass_of_isZero⟩
  refine P.induction_centered (motive := fun X => P.mass X = 0 → IsZero X)
    (by norm_num : (0 : ℝ) < 1 / 4) ?_ ?_ X
  · intro p X h hm
    by_contra hz
    obtain ⟨_, _, hn, _⟩ := P.sector (by linarith) (by linarith) h.1 h.2 hz
    exact (hn.trans_le (P.norm_Z_le_mass X)).ne' hm
  · intro p A X B h ha hb hm
    rw [P.mass_split h] at hm
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (P.mass_nonneg _) (P.mass_nonneg _)).mp hm
    obtain ⟨e⟩ := h.ext.iso₂ (ha h1)
    exact (hb h2).of_iso e

lemma mass_pos_iff : 0 < P.mass X ↔ ¬ IsZero X := by
  rw [← P.mass_eq_zero_iff]
  exact (P.mass_nonneg X).lt_iff_ne.trans ne_comm

lemma mass_iso (e : X ≅ Y) : P.mass X = P.mass Y := by
  rw [mass, mass]
  have h : (fun t => P.Z (P.lower t X)) = fun t => P.Z (P.lower t Y) := by
    funext t
    obtain ⟨e'⟩ := P.lower_iso t e
    exact P.Z_iso e'
  rw [h]

lemma mass_susp (h : C.susp X Y) : P.mass Y = P.mass X := by
  let f := fun t => P.Z (P.lower t Y)
  have ht (t : ℝ) : f (t + 1) = -P.Z (P.lower t X) := P.Z_susp (P.lower_susp h t)
  have he := eVariationOn.comp_eq_of_monotoneOn f (t := Set.univ) (· + 1)
    ((monotone_id.add_const 1).monotoneOn _)
  have hs : Function.Surjective (fun t : ℝ => t + 1) :=
    fun u => ⟨u - 1, sub_add_cancel _ _⟩
  rw [Set.image_univ, hs.range_eq] at he
  rw [mass, mass, ← he]
  exact congrArg _ (Variation.congr fun _ _ _ _ => by
    rw [Function.comp_apply, Function.comp_apply, ht, ht, edist_neg_neg])

lemma mass_lower_low (h : P.Low p X) : P.mass (P.lower p X) = P.mass X := by
  rw [P.mass_cut p X, P.mass_of_isZero (P.upper_zero h), zero_add]

lemma mass_upper_high (h : P.High p X) : P.mass (P.upper p X) = P.mass X := by
  rw [P.mass_cut p X, P.mass_of_isZero (P.lower_zero h), add_zero]

/-- Approximation on a narrow band; this will give the integral formula. -/
lemma norm_Z_sub_mass_smul (hd : 0 < d) (hd' : d < 1 / 2)
    (h : P.Ioc (p - d) (p + d) X) :
    ‖P.Z X - P.mass X • ray p‖ ≤ (1 - Real.cos (π * d) + π * d) * P.mass X := by
  obtain ⟨u, hr, hu⟩ := P.sector_narrow hd hd' h
  have hn : Real.cos (π * d) * P.mass X ≤ ‖P.Z X‖ :=
    (P.cos_mul_mass_le_narrow hd hd' h).trans ((le_abs_self _).trans (abs_turnRe_le ..))
  have hf : ‖P.Z X - P.mass X • ray u‖ ≤ (1 - Real.cos (π * d)) * P.mass X := by
    rw [hr.eq, ← Complex.real_smul, ← sub_smul, norm_smul, norm_ray, mul_one,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (P.norm_Z_le_mass X))]
    rw [neg_sub, sub_mul, one_mul]
    exact sub_le_sub_left hn _
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.mass X • ray u) _).trans
    (add_le_add hf ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (P.mass_nonneg X), mul_comm]
  have hle := (norm_ray_sub_le u p).trans (mul_le_mul_of_nonneg_left hu Real.pi_pos.le)
  exact mul_le_mul_of_nonneg_right hle (P.mass_nonneg X)

open Filter Topology

/-- Compare two functions via the secant bound on arbitrarily narrow bands. -/
lemma le_of_narrow {f g : C → ℝ}
    (hf : ∀ ⦃p A X B⦄, P.IsCut p A X B → f X ≤ f A + f B)
    (hg : ∀ ⦃p A X B⦄, P.IsCut p A X B → g A + g B ≤ g X)
    (h : ∀ ⦃p d Y⦄, 0 < d → d < 1 / 2 → P.Ioc (p - d) (p + d) Y →
      Real.cos (π * d) * f Y ≤ g Y)
    (X : C) : f X ≤ g X := by
  have aux (d : ℝ) (hd : 0 < d) (hd' : d < 1 / 2) :
      ∀ Y, Real.cos (π * d) * f Y ≤ g Y := by
    have hc := cos_pi_mul_pos (by rwa [abs_of_pos hd] : |d| < 1 / 2)
    refine P.induction_centered hd (fun _ _ => h hd hd') ?_
    intro p A Y B t ha hb
    refine (mul_le_mul_of_nonneg_left (hf t) hc.le).trans ?_
    rw [mul_add]
    exact (add_le_add ha hb).trans (hg t)
  have ht : Tendsto (fun d => Real.cos (π * d) * f X) (𝓝[>] 0) (𝓝 (f X)) := by
    have hcont : Continuous (fun d => Real.cos (π * d) * f X) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with d hd
  exact aux d hd.1 hd.2 X

/-- Characterization by cut additivity and the secant bound. -/
lemma eq_mass {m : C → ℝ}
    (hm : ∀ ⦃p A X B⦄, P.IsCut p A X B → m X = m A + m B)
    (h : ∀ ⦃p d Y⦄, 0 < d → d < 1 / 2 → P.Ioc (p - d) (p + d) Y →
      Real.cos (π * d) * m Y ≤ ‖P.Z Y‖ ∧ ‖P.Z Y‖ ≤ m Y)
    (X : C) : m X = P.mass X := by
  apply le_antisymm
  · refine P.le_of_narrow (fun _ _ _ _ t => (hm t).le)
      (fun _ _ _ _ t => (P.mass_split t).ge) ?_ X
    exact fun _ _ _ hd hd' hy => (h hd hd' hy).1.trans (P.norm_Z_le_mass _)
  · refine P.le_of_narrow (fun _ _ _ _ t => (P.mass_split t).le)
      (fun _ _ _ _ t => (hm t).ge) ?_ X
    intro p d Y hd hd' hy
    exact (P.cos_mul_mass_le_narrow hd hd' hy).trans
      (((le_abs_self _).trans (abs_turnRe_le ..)).trans (h hd hd' hy).2)

end Price
end OAI.NumberTheory.Langlands
