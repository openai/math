module

public import OAI.NumberTheory.Langlands.PNT.Cyclic
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.PNT.Higher
import OAI.NumberTheory.Langlands.PNT.Operations

/-!
# Reduction to abelian prime laws

Both fixed and uniform estimates. The exceptional places from `ElementModel`
contribute the higher-degree error, a discriminant term, and the explicit
exclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Finset Real Module
open scoped Classical IsMulCommutative

namespace ChebStep

/-- Cost of the relative ramification locus. -/
def RamSum : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (s : Finset (FinPlace F)),
    (∀ v ∈ s, ¬ v.Unram K) →
    ∑ v ∈ s, log v.q ≤ 2 * finrank ℚ F * logRD K

/-- Target bound per character per base degree; also the corresponding
per-element bound per degree of the ground field. -/
def bill (K : Type) [Field K] [NumberField K] (X : ℝ) : ℝ :=
  √X * (1 + log X) * (logRD K + (1 + log X))

/-- Input prime laws on abelian extensions. -/
def Fixed : Prop :=
  ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra E K] [IsAbelianGalois E K],
    ∃ P : ClassQuotient E Gal(K/E), P.Frobenius ∧
      ∀ χ : Gal(K/E) →* ℂˣ, HasPNT (ideals E) (P.char χ).atPrime
        (if P.char χ = 1 then 1 else 0)

def Price (C : ℝ) : Prop :=
  ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra E K] [IsAbelianGalois E K],
    ∃ P : ClassQuotient E Gal(K/E), P.Frobenius ∧
      ∀ χ : Gal(K/E) →* ℂˣ, ∀ X : ℝ, 1 ≤ X →
        ‖(ideals E).theta (P.char χ).atPrime X - X • (if P.char χ = 1 then (1:ℂ) else 0)‖ ≤
          C * finrank ℚ E * bill K X

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra E K] [Algebra F E] [IsScalarTower F E K]
  [IsGalois F K] [IsAbelianGalois E K]
  {s : Finset Nat.Primes} {g : Gal(K/F)} {f f' : FinPlace F → ℝ}
  {C X : ℝ}

private theorem basic (K : Type) [Field K] [NumberField K] (hX : 1 ≤ X) :
    2 * logRD K + √X * log X ≤ 2 * bill K X := by
  have hr := logRD_nonneg K
  have hl := log_nonneg hX
  have hs := one_le_sqrt.mpr hX
  have hle : 1 ≤ √X * (1 + log X) :=
    one_le_mul_of_one_le_of_one_le hs (by linarith)
  unfold bill
  nlinarith [mul_nonneg (sqrt_nonneg X) (sq_nonneg (log X)), mul_nonneg (sqrt_nonneg X) hl]

theorem exceptional (r : RamSum)
    (h : ElementModel s g f) (h' : ElementModel ∅ g f') (hX : 1 ≤ X) :
    ‖(ideals F).theta f X - (ideals F).theta f' X‖ ≤
      2 * finrank ℚ F * bill K X + finrank ℚ F * s.card * log X := by
  let t := (ideals F).through X
  let m (p : FinPlace F → Prop) [DecidablePred p] (v : FinPlace F) := if p v then log v.q else 0
  let a := m (fun v => ¬ v.Unram K)
  let b := m (fun v => v.q ≠ v.p.val)
  let c := m (fun v => v.p ∈ s)
  have tX {p : FinPlace F → Prop} [DecidablePred p] :
      ∀ v ∈ t.filter p, (v.q : ℝ) ≤ X :=
    fun _ hv => (ideals F).mem_through.mp (mem_filter.mp hv).1
  have total (p : FinPlace F → Prop) [DecidablePred p] : ∑ v ∈ t, m p v = ∑ v ∈ t.filter p, log v.q := (sum_filter ..).symm
  have ha : ∑ v ∈ t, a v ≤ 2 * finrank ℚ F * logRD K := by
    unfold a
    rw [total]
    exact r _ (fun _ hv => (mem_filter.mp hv).2)
  have hb : ∑ v ∈ t, b v ≤ finrank ℚ F * √X * log X := by
    unfold b
    rw [total]
    exact log_sum_higher hX tX (fun _ hv => (mem_filter.mp hv).2)
  have hc : ∑ v ∈ t, c v ≤ finrank ℚ F * s.card * log X := by
    unfold c
    rw [total, ← Nat.cast_mul]
    exact (log_sum_places_le tX).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_places_of_p_mem fun _ hv => (mem_filter.mp hv).2))
      (log_nonneg hX))
  calc
    _ ≤ ∑ v ∈ t, (a v + b v + c v) := by
      rw [Size.theta, Size.theta, ← sum_sub_distrib]
      refine norm_sum_le_of_le _ fun v _ => ?_
      have hl : 0 ≤ log v.q := ((ideals F).L_pos v).le
      rw [← smul_sub, norm_smul]
      change ‖log v.q‖ * _ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg hl]
      have nn (p : FinPlace F → Prop) [DecidablePred p] : 0 ≤ m p v := by unfold m; split <;> positivity
      have ht : log v.q * ‖f v - f' v‖ ≤ log v.q := by
        apply mul_le_of_le_one_right hl
        rw [Real.norm_eq_abs, abs_sub_le_iff]
        exact ⟨sub_le_self _ (h'.nonneg v) |>.trans (h.le_one v),
          sub_le_self _ (h.nonneg v) |>.trans (h'.le_one v)⟩
      unfold a b c m
      split
      · exact ht.trans (le_add_of_le_of_nonneg
          (le_add_of_nonneg_right (nn (fun v => v.q ≠ v.p.val))) (nn (fun v => v.p ∈ s)))
      next hv =>
        rw [zero_add]
        split
        · exact ht.trans (le_add_of_nonneg_right (nn (fun v => v.p ∈ s)))
        next hq =>
          rw [zero_add]
          split
          · exact ht
          next hs =>
            rw [h.eq v (not_ne_iff.mp hq) (not_not.mp hv) hs,
              h'.eq v (not_ne_iff.mp hq) (not_not.mp hv) (notMem_empty _)]
            simp
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      refine add_le_add ?_ hc
      linarith [mul_le_mul_of_nonneg_left (basic K hX) (Nat.cast_nonneg (finrank ℚ F))]

private theorem bill_control (K : Type) [Field K] [NumberField K] :
    Rate.std.Controls (bill K) := by
  have hr := logRD_nonneg K
  refine Rate.Controls.std ((Rate.sharp_controls_iff _).mpr ⟨logRD K + 1, by linarith, ?_⟩)
  intro X hX
  have hl := log_nonneg hX
  calc
    _ ≤ √X * (1 + log X) * ((logRD K + 1) * (1 + log X)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

private theorem log_control : Rate.std.Controls log := by
  refine Rate.Controls.std ((Rate.sharp_controls_iff _).mpr ⟨1, one_pos, ?_⟩)
  intro X hX
  rw [one_mul]
  exact le_trans (by nlinarith [log_nonneg hX])
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_sqrt.mpr hX))

theorem fixed (r : RamSum) (H : Fixed) : ChebotarevLaw .std := by
  constructor
  intro F K _ _ _ _ _ _ s g f h
  obtain ⟨E,a,ab,rfl⟩ := via_abelian g
  obtain ⟨P,hp,hc⟩ := H E K
  have p : HasPNT (ideals F) (P.projected F a) (finrank F K : ℝ)⁻¹ := by
    have low : HasPNT (ideals E) (P.low a) 1 :=
      (P.sample_law a _ hc).degree_one (fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (P.sample_nonneg _ _)]
        exact P.sample_le u a)
    refine (low.controls.const_mul (show 0 ≤ (finrank F K : ℝ)⁻¹ by positivity)).mono ?_
    intro X _
    rw [P.theta_projected F a, smul_eq_mul, mul_comm X, ← mul_sub, norm_mul,
      smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply p.transfer
  refine (((bill_control K).const_mul (show 0 ≤ 2 * (finrank ℚ F : ℝ) by positivity)).add
    (log_control.const_mul (show 0 ≤ (finrank ℚ F : ℝ) * s.card by positivity))).mono ?_
  exact fun _ => exceptional r h (P.projected_model F a hp)

private theorem low_error (P : ClassQuotient E Gal(K/E)) (a : Gal(K/E))
    (hX : 1 ≤ X)
    (hc : ∀ χ : Gal(K/E) →* ℂˣ,
      ‖(ideals E).theta (P.char χ).atPrime X - X • (if P.char χ = 1 then (1:ℂ) else 0)‖ ≤
        C * finrank ℚ E * bill K X) :
    ‖(ideals E).theta (P.low a) X - X‖ ≤
      finrank E K * ((C + 2) * finrank ℚ E * bill K X) := by
  have step : ‖(ideals E).theta (P.sample a) X - X‖ ≤
      finrank E K * (C * finrank ℚ E * bill K X) := by
    refine (P.error_sample a X).trans
      ((sum_le_card_nsmul _ _ _ (fun χ _ => hc χ)).trans ?_)
    rw [ClassQuotient.card_characters, IsGalois.card_aut_eq_finrank, nsmul_eq_mul]
  have side : ‖(ideals E).theta (P.low a) X - (ideals E).theta (P.sample a) X‖ ≤
      finrank E K * (finrank ℚ E * √X * log X) := by
    have ht : (ideals E).theta (P.low a) X - (ideals E).theta (P.sample a) X =
        (ideals E).theta (fun u => P.low a u - P.sample a u) X := by
      simp [Size.theta, mul_sub, sum_sub_distrib]
    rw [ht]
    refine theta_higher (by positivity) hX ?_ ?_
    · intro u hu
      exact sub_eq_zero.mpr (ite_eq_left hu)
    · intro u hu
      rw [ClassQuotient.low, ite_eq_right hu, zero_sub, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (P.sample_nonneg u a), ← IsGalois.card_aut_eq_finrank]
      exact P.sample_le ..
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add side step).trans ?_)
  have hle : √X * log X ≤ 2 * bill K X := by
    linarith [basic K hX, logRD_nonneg K]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
    (Nat.cast_nonneg (finrank ℚ E))) (Nat.cast_nonneg (finrank E K))]

theorem uniform (r : RamSum) (hC : 0 ≤ C) (H : Price C) :
    ChebotarevBound (C + 4) := by
  constructor
  intro F K _ _ _ _ _ _ s g f h X hX
  obtain ⟨E,a,ab,rfl⟩ := via_abelian g
  obtain ⟨P,hp,hc⟩ := H E K
  have d : 0 < (finrank F K : ℝ) := Nat.cast_pos.mpr finrank_pos
  have he : (finrank ℚ E : ℝ) * finrank E K = (finrank ℚ F : ℝ) * finrank F K := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, finrank_mul_finrank, finrank_mul_finrank]
  have main : ‖(ideals F).theta (P.projected F a) X - X * (finrank F K : ℝ)⁻¹‖ ≤
      (C + 2) * finrank ℚ F * bill K X := by
    rw [P.theta_projected F a, mul_comm X, ← mul_sub, norm_mul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr d.le), inv_mul_le_iff₀ d]
    refine (low_error P a hX (fun χ => hc χ X hX)).trans (le_of_eq ?_)
    linear_combination ((C + 2) * bill K X) * he
  have side := exceptional r h (P.projected_model F a hp) hX
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add side main).trans ?_)
  have hl := log_nonneg hX
  have hs : 0 ≤ (C + 3) * finrank ℚ F * s.card * log X := by positivity
  change _ ≤ _ * (bill K X + _)
  linear_combination hs

end OAI.NumberTheory.Langlands.PNT.ChebStep
