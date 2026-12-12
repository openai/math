module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Arithmetic limit API: density and step prices
-/

public section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} {u : Ultrafilter ι}

namespace Controlled
variable {α : ι → Type} {ρ c d : (Σ i, α i) → ℝ}

lemma zero : Controlled u ρ (fun _ ↦ 0) :=
  ⟨0, le_rfl, by simp⟩

lemma mono (hc : Controlled u ρ c)
    (h : ∀ᶠ i in u, ∀ x, |d ⟨i, x⟩| ≤ |c ⟨i, x⟩|) :
    Controlled u ρ d := by
  obtain ⟨C, nC, hC⟩ := hc
  exact ⟨C, nC, (h.and hC).mono fun _ hi x ↦ (hi.1 x).trans (hi.2 x)⟩

lemma abs (hc : Controlled u ρ c) : Controlled u ρ (fun z ↦ |c z|) :=
  hc.mono (by simp)

lemma neg (hc : Controlled u ρ c) : Controlled u ρ (fun z ↦ - c z) :=
  hc.mono (by simp)

lemma add (hc : Controlled u ρ c) (hd : Controlled u ρ d) :
    Controlled u ρ (fun z ↦ c z + d z) := by
  obtain ⟨C, nC, hC⟩ := hc
  obtain ⟨D, nD, hD⟩ := hd
  refine ⟨C + D, add_nonneg nC nD, ?_⟩
  filter_upwards [hC, hD] with i hc hd x
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (hc _) (hd _))

lemma sub (hc : Controlled u ρ c) (hd : Controlled u ρ d) :
    Controlled u ρ (fun z ↦ c z - d z) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

lemma const_mul (a : ℝ) (hc : Controlled u ρ c) :
    Controlled u ρ (fun z ↦ a * c z) := by
  obtain ⟨C, nC, hC⟩ := hc
  refine ⟨|a| * C, mul_nonneg (abs_nonneg _) nC, hC.mono fun i hi x ↦ ?_⟩
  rw [mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left (hi _) (abs_nonneg _)

variable {J : Type*} [Fintype J] {f : J → (Σ i, α i) → ℝ}

lemma sum (hf : ∀ j, Controlled u ρ (f j)) : Controlled u ρ (fun z ↦ ∑ j, f j z) := by
  choose C nC hC using hf
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ ↦ nC j), ?_⟩
  filter_upwards [eventually_all.mpr hC] with i hi x
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ ↦ hi j x)

/-- Domination by any one of a finite family at each point. -/
lemma cases (hf : ∀ j, Controlled u ρ (f j))
    (h : ∀ᶠ i in u, ∀ x, d ⟨i, x⟩ = 0 ∨ ∃ j, |d ⟨i, x⟩| ≤ |f j ⟨i, x⟩|) :
    Controlled u ρ d := by
  apply (sum fun j ↦ (hf j).abs).mono
  filter_upwards [h] with i hi x
  rcases hi x with hz|⟨j, hj⟩
  · rw [hz, abs_zero]
    exact abs_nonneg _
  · exact hj.trans ((Finset.single_le_sum (f := fun j ↦ |f j ⟨i, x⟩|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (le_abs_self _))

lemma select (hf : ∀ j, Controlled u ρ (f j)) (g : (Σ i, α i) → J) :
    Controlled u ρ (fun z ↦ f (g z) z) :=
  cases hf (Eventually.of_forall fun _ _ ↦ Or.inr ⟨_, le_rfl⟩)

lemma iSup [Nonempty J] (hf : ∀ j, Controlled u ρ (f j)) :
    Controlled u ρ (fun z ↦ ⨆ j, f j z) := by
  apply cases hf
  exact Eventually.of_forall fun i x ↦ Or.inr
    ((exists_eq_ciSup_of_finite (f := fun j ↦ f j ⟨i, x⟩)).imp fun j hj ↦ by rw [hj])

end Controlled

/-- Multiplicity property (log of the absolute value is a multiple of the
local step where this is positive). -/
@[expose] def Ticks (d x : ℝ) : Prop :=
  0 < d → ∃ n : ℤ, Real.log x = n * d

namespace Ticks

variable {d x : ℝ}

lemma le_abs_log (h : Ticks d x) (hx : 0 < x) (hne : x ≠ 1) : d ≤ |Real.log x| := by
  by_cases hd : 0 < d
  · obtain ⟨n, hn⟩ := h hd
    have h0 : n ≠ 0 := by
      rintro rfl
      exact hne (by rw [← Real.exp_log hx, hn]; simp)
    rw [hn, abs_mul, abs_of_pos hd]
    refine le_mul_of_one_le_left hd.le ?_
    exact_mod_cast show (1 : ℤ) ≤ |n| from Int.add_one_le_iff.mpr (abs_pos.mpr h0)
  · exact (le_of_not_gt hd).trans (abs_nonneg _)

end Ticks

section NumberField
variable {K : Type} [Field K] [NumberField K]

lemma step_nonneg (w : Place K) : 0 ≤ step w := by
  cases w with
  | inf _ => exact le_rfl
  | fin v => exact Real.log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le)

lemma step_comap {L : Type} [Field L] [NumberField L] (f : K →+* L) (w : Place L) :
    step (w.comap f) = step w := by simp [step]

lemma ticks_fin (w : FinPlace K) (x : K) :
    Ticks (Real.log w.resPrime.val / w.e) (w.abv x) := by
  intro _
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp : 0 < (w.resPrime.val : ℝ) := by exact_mod_cast w.resPrime.prop.pos
  rw [w.abv_eq_step hx, Real.log_zpow, FinPlace.step, Real.log_rpow hp,
    mul_comm ((w.e : ℝ)⁻¹), ← div_eq_mul_inv]
  exact ⟨_, rfl⟩

lemma ticks_rat (w : Place ℚ) (x : ℚ) : Ticks (step w) (w.abv x) := by
  cases w with
  | inf _ => exact fun h ↦ (lt_irrefl (0 : ℝ) h).elim
  | fin v =>
    have he : v.e = 1 := (mul_eq_one.mp (Place.fin v).rat_deg).1
    exact (show Real.log v.resPrime.val / v.e = step (.fin v) by rw [he]; simp [step]) ▸
      ticks_fin v x

lemma ticks_ratCast (w : Place K) (x : ℚ) : Ticks (step w) (w.abv (x : K)) := by
  have h := ticks_rat (w.comap (algebraMap ℚ K)) x
  rw [step_comap, Place.abv_comap] at h
  exact h

end NumberField

variable {F : Type} [Field F] {h : ι → ℝ} {N : ι → Type}
    [∀ i, Field (N i)] [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N}
    (L : ArithmeticLimit u h N φ)

local notation "Z" => Σ i, Place (N i)

lemma step_lim {v : L.V} (hv : 0 < L.τ v) :
    Tendsto (fun z ↦ step z.2 / L.scl z) (L.spot v) (𝓝 (L.τ v)) :=
  (L.τ_lim v).resolve_right (fun h ↦ hv.ne' h.1)

lemma eventual_fin {v : L.V} (hv : 0 < L.τ v) :
    ∀ᶠ z : (Z) in L.spot v, ¬ z.2.IsInf := by
  filter_upwards [(L.step_lim hv).eventually (lt_mem_nhds hv)] with z hz h
  simp [step, show z.2.base = none from h] at hz

lemma ticks_of_limit (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    {d : (Z) → ℝ} {t : ℝ}
    (hd : Tendsto (fun z ↦ d z / L.scl z) (L.spot v) (𝓝 t))
    (htick : ∀ᶠ z : (Z) in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    Ticks t (L.G.abs v x) := by
  intro ht
  obtain ⟨n, hn⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto
    ((L.val_lim v hX).div hd ht.ne') (by
      filter_upwards [hd.eventually (lt_mem_nhds ht), htick] with z hz hi
      obtain ⟨n, hn⟩ := hi ((div_pos_iff_of_pos_right (L.scl_pos z)).mp hz)
      exact ⟨n, (eq_div_iff hz.ne').mpr (by dsimp only; rw [hn, mul_div_assoc])⟩)
  exact ⟨n, (div_eq_iff ht.ne').mp hn.symm⟩

lemma ticks_rational {K : Type} [Field K] {σ : K →+* F}
    (hσ : RationalImage u φ σ) (v : L.V) (x : K) :
    Ticks (L.τ v) (L.G.abs v (σ x)) := by
  obtain ⟨X, hX⟩ := hσ x
  exact fun ht ↦ L.ticks_of_limit v hX (d := fun z ↦ step z.2) (L.step_lim ht)
    (Eventually.of_forall fun _ ↦ ticks_ratCast _ _) ht

lemma eventual_pos (v : L.V) {x X} (hX : Ultrafield.mk X = φ x) (hx : x ≠ 0) :
    ∀ᶠ z : (Z) in L.spot v, 0 < z.2.abv (X z.1) :=
  ((L.proj v).eventually (Ultrafield.mk_ne_zero.mp
    (hX ▸ (map_ne_zero φ).mpr hx))).mono fun z hz ↦ z.2.abv.pos hz

lemma eventual_unit_of_lt (v : L.V) {x X} (hX : Ultrafield.mk X = φ x) (hx : x ≠ 0)
    {d : (Z) → ℝ} {t : ℝ}
    (ht : |Real.log (L.G.abs v x)| < t)
    (hd : ∀ᶠ z in L.spot v, t ≤ d z / L.scl z)
    (htick : ∀ᶠ z in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    ∀ᶠ z : (Z) in L.spot v, z.2.abv (X z.1) = 1 := by
  filter_upwards [L.eventual_pos v hX hx, hd, htick,
    (L.val_lim v hX).abs.eventually (gt_mem_nhds ht)] with z hp hz hi h
  rw [abs_div, abs_of_pos (L.scl_pos z)] at h
  exact not_not.mp fun hn ↦ ((div_lt_div_iff_of_pos_right (L.scl_pos z)).mp
    (h.trans_le hz)).not_ge (hi.le_abs_log hp hn)

lemma eventual_nonunit (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    (hne : L.G.abs v x ≠ 1) :
    ∀ᶠ z : (Z) in L.spot v, z.2.abv (X z.1) ≠ 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, Ultrafield.mk_eq_zero] at hX
    filter_upwards [(L.proj v).eventually hX] with z hz
    simp [hz]
  have hl : Real.log (L.G.abs v x) ≠ 0 :=
    fun e ↦ hne (by rw [← Real.exp_log ((L.G.abs v).pos hx), e, Real.exp_zero])
  filter_upwards [(L.val_lim v hX).eventually (compl_singleton_mem_nhds hl)] with z hz h
  exact hz (by simp [h])

lemma eventual_unit_iff (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    {d : (Z) → ℝ} {t : ℝ}
    (hd : Tendsto (fun z ↦ d z / L.scl z) (L.spot v) (𝓝 t)) (ht : 0 < t)
    (htick : ∀ᶠ z in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    ∀ᶠ z : (Z) in L.spot v, z.2.abv (X z.1) = 1 ↔ L.G.abs v x = 1 := by
  by_cases he : L.G.abs v x = 1
  · have hx : x ≠ 0 := by rintro rfl; simp at he
    simp only [he, iff_true]
    obtain ⟨r, rp, hr⟩ := exists_between ht
    exact L.eventual_unit_of_lt v hX hx (by simpa [he] using rp)
      (hd.eventually (le_mem_nhds hr)) htick
  · simpa only [he, iff_false] using L.eventual_nonunit v hX he

lemma total_limit {c} (hc : Controlled u L.ρ c) {g : L.V → ℝ}
    (hg : ∀ v, Tendsto (fun z ↦ c z / L.scl z) (L.spot v) (𝓝 (g v))) :
    Integrable g L.G.μ ∧
    Tendsto (fun i ↦ (∑ᶠ w : Place (N i), w.weight * c ⟨i, w⟩) / h i) u
      (𝓝 (∫ v, g v ∂L.G.μ)) := by
  obtain ⟨g', hint, hg', ht⟩ := L.integral hc
  have he : g = g' := funext fun v ↦ tendsto_nhds_unique (hg v) (hg' v)
  exact he.symm ▸ And.intro hint ht

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
