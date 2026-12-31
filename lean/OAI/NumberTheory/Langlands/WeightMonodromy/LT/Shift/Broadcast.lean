module

import OAI.NumberTheory.Langlands.DegreeOne
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Rate
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Desk
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Smooth.SmoothAPI
import OAI.NumberTheory.Langlands.TranslatesBasic
import OAI.NumberTheory.Langlands.TranslatesOps

/-!
# Reducing smooth cancellation to the studio and staff
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

open _root_.NumberField _root_.Filter Incidence.Packets Real
open scoped ContDiff

local notation "G" => AbsGal ℚ

section Statistics
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable {r : ℝ}

lemma Profile.project {φ : ℝ → ℝ → ℂ} (h : Profile r φ)
    (p : ℂ →L[ℝ] ℝ) (hp : ∀ z, ‖p z‖ ≤ ‖z‖) :
    Profile r (fun T => p ∘ φ T) := by
  constructor
  · filter_upwards [h.1] with T ht
    exact ⟨p.contDiff.comp ht.1, fun x hx => ht.2 (fun e => hx
      (show p (φ T x) = 0 by rw [e, map_zero]))⟩
  · intro n ε hε
    filter_upwards [h.1, h.2 n ε hε] with T ht q x
    rw [iteratedDeriv_eq_iteratedFDeriv,
      p.iteratedFDeriv_comp_left ht.1.contDiffAt (i := n) (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))]
    apply (hp _).trans
    specialize q x
    rwa [iteratedDeriv_eq_iteratedFDeriv] at q

lemma absorb (c y : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, c * exp ((y + ε/2)*T) ≤ exp ((y+ε)*T) := by
  filter_upwards [eventually_ge_atTop (c / (ε/2))] with T ht
  have hc : c ≤ exp (T*(ε/2)) := by
    linarith [(div_le_iff₀ (half_pos he)).mp ht, add_one_le_exp (T*(ε/2))]
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [← exp_add]; exact le_of_eq (by ring_nf)

def complexStat (t : FinPlace ℚ → 𝓞 E) (T : ℝ) (s : Finset (FinPlace ℚ))
    (φ : ℝ → ℂ) (i j : Axis E) : ℂ :=
  ∑ q ∈ s, weight q * φ (log q.q - T) * actionRow i (t q) j

variable {t : FinPlace ℚ → 𝓞 E} {s : Finset (FinPlace ℚ)} {T : ℝ}

lemma complexStat_parts (φ : ℝ → ℂ) (i j : Axis E) :
    complexStat t T s φ i j =
      statistic t T s (Complex.reCLM ∘ φ) i j +
        statistic t T s (Complex.imCLM ∘ φ) i j * Complex.I := by
  unfold complexStat statistic
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  generalize log q.q - T = y
  conv_lhs => rw [← Complex.re_add_im (φ y)]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

lemma basis_formula (σ : E →+* ℂ) (t : 𝓞 E) (j : Axis E) :
    σ t * σ (basis E j) =
    ∑ i, σ (basis E i) * (actionRow i t j : ℂ) := by
  have eq := (basis E).sum_repr (t*basis E j)
  apply_fun (fun x : 𝓞 E => σ x) at eq
  simpa [actionRow, coords, mul_comm] using eq.symm

lemma expansion (φ : ℝ → ℂ) (σ : E →+* ℂ) (j : Axis E) :
    (∑ q ∈ s, weight q * φ (log q.q - T) * σ (t q)) * σ (basis E j) =
    ∑ i, σ (basis E i) * complexStat t T s φ i j := by
  unfold complexStat
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_assoc, basis_formula, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

structure Studio (t : FinPlace ℚ → 𝓞 E) (α : ℝ) (c : Codec E K) (R : Rows G K) : Prop where
  exists_index : Nonempty R.ι
  nonneg : 0 ≤ α
  bound : ∃ C > 0, ∀ q, house (t q:E) ≤ C * (q.q : ℝ) ^ α
  staff (k) : Nonempty (Staff c R t k)

variable {α : ℝ} {φ : ℝ → ℝ → ℂ}

theorem Studio.output {c : Codec E K} {R : Rows G K}
    (st : Studio t α c R) (h : ScalarRate) (hr : 0 < r) (hp : Profile r φ)
    (z : E) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ σ : E →+* ℂ, ∀ s, FullWindow (r+3) T s →
      ‖∑ q ∈ s, weight q * φ T (log q.q - T) * σ (z * (t q:E))‖ ≤
        exp ((α-1/2+ε)*T) := by
  rw [eventually_all]
  intro σ
  have := st.exists_index
  obtain ⟨C, hC, b⟩ := st.bound
  obtain ⟨j⟩ : Nonempty (Axis E) := Fintype.card_pos_iff.mp (by rw [axis_card]; exact Module.finrank_pos)
  let d := σ (basis E j)
  have hd : d ≠ 0 := (map_ne_zero σ).mpr (by exact_mod_cast (basis E).ne_zero j)
  let A (i) := (σ z / d) * σ (basis E i)
  filter_upwards [
    h c R t _ _ _ _ st.nonneg hC hr b st.staff
      (hp.project Complex.reCLM Complex.abs_re_le_norm) _ (half_pos he),
    h c R t _ _ _ _ st.nonneg hC hr b st.staff
      (hp.project Complex.imCLM Complex.abs_im_le_norm) _ (half_pos he),
    absorb (∑ i, ‖A i‖ * 2) (α-1/2) he]
    with T re im cost s hs
  have eq :
      (∑ q ∈ s, weight q * φ T (log q.q - T) * σ (z * (t q:E))) =
      ∑ i, A i * complexStat t T s (φ T) i j := by
    simp only [A, mul_assoc (σ z / d), ← Finset.mul_sum, ← expansion]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul]
    change _ = _ * (_ * d)
    field_simp
  rw [eq]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    ((Finset.sum_mul ..).symm.le.trans cost))
  rw [norm_mul, mul_assoc]
  gcongr
  rw [complexStat_parts]
  apply (norm_add_le ..).trans
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, two_mul]
  exact add_le_add (re s hs i j) (im s hs i j)

end Statistics

local notation "Q" => AlgClosure ℚ

variable {α : ℝ} {t : FinPlace ℚ → Q}

def Broadcast (α : ℝ) (t : FinPlace ℚ → Q) : Prop :=
  ∀ {r : ℝ} {φ : ℝ → ℝ → ℂ}, 0 < r → Profile r φ →
    ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ T in atTop, ∀ σ : Q →+* ℂ, ∀ s, FullWindow (r+3) T s →
        ‖∑ q ∈ s, weight q * φ T (log q.q - T) * σ (t q)‖ ≤ exp ((α-1/2+ε)*T)

lemma Broadcast.transfer {t' : FinPlace ℚ → Q} (h : Broadcast α t)
    (he : t =ᶠ[cofinite] t') : Broadcast α t' := by
  intro r φ hr hp ε heps
  obtain ⟨B, hB⟩ := ((mem_cofinite.mp he).image (fun q => log q.q)).bddAbove
  filter_upwards [h hr hp heps, eventually_gt_atTop (B+r+3)] with T ht high σ s hs
  convert ht σ s hs using 2
  refine Finset.sum_congr rfl fun q hq => ?_
  have eq : t q = t' q := by
    by_contra hn
    linarith [show log q.q ≤ B from hB ⟨q, hn, rfl⟩, abs_le.mp ((hs q).mp hq)]
  rw [eq]

lemma Broadcast.zero : Broadcast α (fun _ => 0) := by
  intro _ _ _ _ _ _
  filter_upwards with T σ s _
  simpa using (exp_pos _).le

def ClearSky {p : ℕ} [Fact p.Prime] (f : G → QpBar p) :=
  ∀ j : ℕ, ⇑(cycloPow ℚ p j) ∉ translateSpan f

def Staffing : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {f : G → QpBar p} {ι : Q →+* QpBar p}
    {E : LField} (d : Desk f ι E) (y : FinPlace ℚ → 𝓞 E),
    FrobeniusFunction f → ClearSky f →
    (∀ᶠ q in cofinite, d.R.coeff q.aFrob = d.c.emb (y q)) →
    ∀ k, Nonempty (Staff d.c d.R y k)


theorem toBroadcast (st : Staffing) (h : ScalarRate)
    {p : ℕ} [Fact p.Prime] {f : G → QpBar p} (hf : FrobeniusFunction f)
    (hs : ClearSky f) {ι : Q →+* QpBar p}
    {E₀ : LField} {C : ℝ} {m : ℕ} (mp : 0 < m) (hα : 0 ≤ α)
    (data : ∀ᶠ v in cofinite, t v ∈ E₀.subfield ∧ f v.aFrob = ι (t v) ∧
        IsIntegral ℤ (m * t v) ∧ AllNormLe (t v) (C * (v.q : ℝ) ^ α)) :
    Broadcast α t := by
  by_cases f0 : f = 0
  · subst f
    exact Broadcast.zero.transfer (data.mono fun q h => ι.injective ((map_zero _).trans h.2.1))
  have mn : (m : QpBar p) ≠ 0 := by exact_mod_cast mp.ne'
  let g := (m : QpBar p) • f
  have hg : FrobeniusFunction g := hf.smul _
  have hc : ClearSky g := by
    simpa [ClearSky, g, translateSpan_smul mn] using hs
  obtain ⟨E, ⟨d⟩, ge⟩ := ((eventually_desk ι hg (smul_ne_zero mn f0)).and
    (eventually_ge_atTop E₀)).exists
  let s : E := d.γ * m
  have sn : s ≠ 0 := mul_ne_zero d.nz (by exact_mod_cast mp.ne')
  let B := max 1 (house s * C)
  have bp : 0 < B := by unfold B; positivity
  have loc (q : FinPlace ℚ) : ∃ y : 𝓞 E, house (y:E) ≤ B * (q.q : ℝ) ^ α ∧
      (t q ∈ E₀.subfield ∧ f q.aFrob = ι (t q) ∧
       IsIntegral ℤ (m * t q) ∧ AllNormLe (t q) (C * (q.q : ℝ) ^ α) →
        d.R.coeff q.aFrob = d.c.emb y ∧ E.emb (s⁻¹ * y) = t q) := by
    by_cases good : t q ∈ E₀.subfield ∧ f q.aFrob = ι (t q) ∧
      IsIntegral ℤ (m * t q) ∧ AllNormLe (t q) (C * (q.q : ℝ) ^ α)
    swap
    · exact ⟨0, by simpa [house] using (show 0 ≤ B * (q.q:ℝ)^α by positivity), fun h => (good h).elim⟩
    obtain ⟨mem, eq, int, norm⟩ := good
    obtain ⟨x, ex⟩ := LField.mem_subfield.mp (LField.subfield_le.mpr ge mem)
    have housex : house x ≤ C * (q.q : ℝ) ^ α :=
      (pi_norm_le_iff_of_nonneg norm.nonneg).mpr <| allNormLe_iff.mp
        ((allNormLe_map_iff E.emb).mp (by rwa [ex]))
    have v : g q.aFrob = ι (E.emb (m*x)) := by simp [g, eq, ex]
    have u := d.preserve v 1 (by
      rw [Nat.cast_one, one_mul, v, map_mul E.emb, map_natCast, ex]
      exact int.map (ι.toIntAlgHom))
    rw [Nat.cast_one, one_mul, ← mul_assoc] at u
    refine ⟨⟨s*x, u⟩, (house_mul_le s x).trans ?_, fun _ => ⟨?_, ?_⟩⟩
    · apply (mul_le_mul_of_nonneg_left housex (house_nonneg _)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · simpa [s, mul_assoc] using d.local_eq v
    · change E.emb (s⁻¹*(s*x)) = _
      rw [inv_mul_cancel_left₀ sn, ex]
  choose y bound co using loc
  have studio : Studio y α d.c d.R :=
    ⟨inferInstance, hα, ⟨B, bp, bound⟩, st d y hg hc (data.mono (fun q h => (co q h).1))⟩
  have pre : Broadcast α (fun q => E.emb (s⁻¹ * y q)) := by
    intro r φ hr hp ε heps
    exact (studio.output h hr hp s⁻¹ heps).mono (fun T ht σ => ht (σ.comp E.emb))
  exact pre.transfer (data.mono (fun q h => (co q h).2))

lemma window_exists (μ T : ℝ) : ∃ s, FullWindow μ T s := by
  have late : ∀ᶠ q : FinPlace ℚ in cofinite, T + μ < log q.q :=
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp FinPlace.tendsto_q_cofinite).eventually
      (eventually_gt_atTop _)
  have fin : {q : FinPlace ℚ | |log q.q - T| ≤ μ}.Finite :=
    (mem_cofinite.mp late).subset (fun q (h : |log q.q - T| ≤ μ) (high : T + μ < log q.q) =>
      not_lt_of_ge (abs_le.mp h).2 (by linarith))
  exact ⟨fin.toFinset, fun _ => Set.Finite.mem_toFinset _⟩

theorem smooth_of (st : Staffing) (h : ScalarRate) : Smooth := by
  intro p _ f hf hs ι E t m C α hE mp hα data R φ hp hd ε he
  have ht : Broadcast α t := toBroadcast st h hf hs (E₀ := ⟨E, hE⟩) mp hα data
  let r := max 1 R
  have hr := le_max_right 1 R
  have profile : Profile r (fun T => φ (exp T)) := by
    constructor
    · exact (tendsto_exp_atTop.eventually hp).mono fun T h =>
        ⟨h.1, h.2.trans (Set.Icc_subset_Icc (neg_le_neg hr) hr)⟩
    · intro j e he
      filter_upwards [tendsto_exp_atTop.eventually (hd j e he)] with T h x
      simpa only [← exp_mul, mul_comm T] using h x
  filter_upwards [eventually_gt_atTop 0, hp,
    tendsto_log_atTop.eventually (ht (by unfold r; positivity) profile he)]
    with X hX ok late σ
  obtain ⟨s, hS⟩ := window_exists (r+3) (log X)
  have divlog (q : FinPlace ℚ) : log (q.q / X) = log q.q - log X :=
    log_div (by exact_mod_cast (zero_lt_one.trans q.one_lt_q).ne') hX.ne'
  rw [tsum_eq_sum (s := s), rpow_def_of_pos hX, mul_comm (log X)]
  · convert late σ s hS using 2
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [divlog, exp_log hX, weight]
    push_cast; ring
  · intro q hq
    rw [divlog]
    suffices φ X (log q.q - log X) = 0 by rw [this, mul_zero]
    by_contra hn
    exact hq ((hS q).mpr ((abs_le.mpr (ok.2 hn)).trans (by unfold r; linarith)))

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
