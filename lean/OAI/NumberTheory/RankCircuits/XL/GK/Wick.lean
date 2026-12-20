module

public import OAI.NumberTheory.RankCircuits.XL.GK.Shade
public import OAI.NumberTheory.RankCircuits.XL.GK.Amplify
public import OAI.NumberTheory.RankCircuits.XL.GK.Tack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve Filter

variable {x : X} {N : ℕ} [NeZero N]

lemma puff_exists (hx : x ∈ full N) (hf : far x ≤ 1) :
    ∃ P, qxp x = puff N P := by
  obtain ⟨s,hs⟩ := reads hx
  have ho : LaurentSeries.HasOrder s 0 := hs.far_le_one.mp hf
  refine ⟨mk fun i => s.coeff i, ?_⟩
  rw [hs,puff_apply]
  congr 1
  ext i
  by_cases h : i < 0
  · rw [ho.coeff_eq_zero h, (LaurentSeries.hasOrder_coe _).coeff_eq_zero h]
  · lift i to ℕ using le_of_not_gt h
    rw [LaurentSeries.coeff_coe_powerSeries,coeff_mk]

lemma puff_zero (hf : far x < 1) {P} (hp : qxp x = puff N P) : constantCoeff P = 0 := by
  rw [far_def,← mag_zero,mag_strictAnti.lt_iff_gt] at hf
  rw [← coeff_zero_eq_constantCoeff_apply, ← puff_coeff (N:=N), ← hp,
    Nat.cast_zero, zero_div]
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop hf

lemma wick_ink {K : Subfield ℂ} (hk : x ∈ based K) {P} (hp : qxp x = puff N P) :
    P ∈ ink K.toSubring := by
  refine mem_ink.mpr fun i => ?_
  rw [← puff_coeff (N:=N), ← hp]
  exact mem_based.mp hk _

open CongruenceSubgroup in
omit [NeZero N] in
lemma skew_gamma : skew N ∈ Γ(N) := by
  rw [Gamma_mem]
  simp [skew]

open UpperHalfPlane in
lemma wick_glow (hl : Light x) (hx : x ∈ full N) {P} (hp : qxp x = puff N P)
    {A : ℝ} (h : ∀ τ : ℍ, τ.im = 1/N^5 → ‖face x τ‖ ≤ Real.exp A) :
    Glow N P A := by
  have w := hl.weak hx
  refine ⟨face x,?_,fun τ => ?_,h⟩
  · intro τ
    have e := w.hasSum τ
    rwa [(hl.read hx).unique hp] at e
  · rw [← slash_weight_zero (face x),w.fixed _ skew_gamma]

variable [Weighted]

lemma puff_tint (σ : Gal(ℂ/ℚ)) {P} (hp : qxp x = puff N P) :
    qxp (diagAct σ x) = puff N (tint σ P) := by
  ext i; rw [diagAct_coeff,hp,puff_map]; rfl

def Glint (b : ℕ) [NeZero b] (K : Subfield ℂ) : Prop :=
  ∃ x, Light x ∧ x ∈ fiber b K ∧ x ≠ 0 ∧ far x < 1 ∧
    ∀ i, IsIntegral ℤ ((qxp x).coeff i)

lemma glint_exists {K : Subfield ℂ} [NumberField K]
    (hl : Light x) (hx : x ∈ fiber N K) (hn : x ≠ 0) (hf : far x < 1) :
    Glint N K := by
  obtain ⟨d,hd,hi⟩ := primitive_denominator hl hx.2
  have dc : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  refine ⟨constX d * x,(Light.const _).mul hl,mul_mem
    (constX_mem_fiber.mpr (intCast_mem ..)) hx,
    mul_ne_zero ((map_ne_zero _).mpr dc) hn, by rw [map_mul,far_const dc,one_mul]; exact hf, ?_⟩
  intro i
  rw [map_mul,qxp_constX,HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero]
  exact hi i

lemma glint_lamp {K : Subfield ℂ} [NumberField K] {b : ℕ} [NeZero b]
    (h : Glint b K) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], b ∣ N → ∀ L : Subfield ℂ, K ≤ L →
      ∃ D, Lamp L N D := by
  obtain ⟨x,hl,hx,hn,hf,hi⟩ := h
  obtain ⟨P,hp⟩ := puff_exists hx.1 hf.le
  let H (N : ℕ) (g : ℂ⟦X⟧) : Prop :=
    ∀ [NeZero N], b ∣ N → ∀ D, puff b g = puff N D → Glow N D ((N:ℝ)^6)
  have hu : ∀ᶠ N : ℕ in atTop, ∀ σ, H N (tint σ P) := by
    refine uniform_tint (L:=K) (mem_ink.mp (wick_ink hx.2 hp)) fun σ => ?_
    have hs := diagAct_full hx.1 σ
    have ls := hl.diagonal σ
    filter_upwards [shade (ls.weak hs)] with N hN
    intro _ hd D e
    exact wick_glow ls (full_mono hd hs) ((puff_tint σ hp).trans e) hN
  filter_upwards [hu] with N hN _ hd L hL
  obtain ⟨D,e⟩ := puff_exists (full_mono hd hx.1) hf.le
  refine ⟨D,?_,puff_zero hf e,wick_ink (based_mono hL hx.2) e,
    fun i => ?_, ⟨x,e⟩, fun σ => hN σ hd _ ((puff_tint σ hp).symm.trans (puff_tint σ e))⟩
  · rintro rfl; exact (map_ne_zero qxp).mpr hn (by rw [e,map_zero])
  · rw [← puff_coeff (N:=N), ← e]; exact hi _

end OAI.NumberTheory.RankCircuits.XL.GK
