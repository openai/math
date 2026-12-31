module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.Subadditive

/-!
# Localizations and readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open RingTheory.Langlands

open Filter Topology

variable {k L B C : Type} [Field k] [Ring L] [Algebra k L]
  [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
  {m : Meter k L} {r : Reading k L B}

lemma ok_fixed {f : B →ₐ[k] L} (hf : ∀ b, m.rat (f b)) :
    (fixed f).OK m where
  pos _ := zero_lt_one
  rat _ b := hf b
  bound b := ⟨m.height (f b), fun _ => (mul_one _).ge⟩

@[simp] lemma fixed_weight (f : B →ₐ[k] L) (n) : (fixed f).weight n = 1 := rfl
@[simp] lemma fixed_eval (f : B →ₐ[k] L) (n) : (fixed f).eval n = f := rfl
@[simp] lemma comp_weight (f : C →ₐ[k] B) : (r.comp f).weight = r.weight := rfl
lemma comp_eval (f : C →ₐ[k] B) (n) : (r.comp f).eval n = (r.eval n).comp f := rfl
@[simp] lemma comp_eval_apply (f : C →ₐ[k] B) (n c) :
    (r.comp f).eval n c = r.eval n (f c) := rfl

lemma OK.comp (hr : r.OK m) (f : C →ₐ[k] B) : (r.comp f).OK m where
  pos := hr.pos
  rat n _ := hr.rat n _
  bound _ := hr.bound _

lemma denom_iff {x} : x ∈ r.denom ↔ ∀ n, IsUnit (r.eval n x) := Iff.rfl
lemma comp_denom (f : C →ₐ[k] B) : (r.comp f).denom = r.denom.comap f := rfl

section lift
variable {M : Submonoid B} (hM : M ≤ r.denom)
variable (r) in
/-- Extend along a localization. -/
def lift : Reading k L (Localization M) where
  weight := r.weight
  eval n := LocalizationNC.liftAlgHom _ (f := r.eval n) (fun x => hM x.2 n)

@[simp] lemma lift_weight : (r.lift hM).weight = r.weight := rfl

@[simp] lemma lift_eval (n b) :
    (r.lift hM).eval n (algebraMap B _ b) = r.eval n b :=
  LocalizationNC.lift_algebraMap _ _ _

lemma lift_eval_of_mul {z : Localization M} {x : B} {y : M}
    (hz : z * algebraMap B _ y = algebraMap B _ x) (n) :
    (r.lift hM).eval n z = r.eval n x * Ring.inverse (r.eval n y) := by
  apply_fun (r.lift hM).eval n at hz
  rw [map_mul, lift_eval, lift_eval] at hz
  rw [← hz, mul_assoc, Ring.mul_inverse_cancel _ (hM y.2 n), mul_one]

@[simp] lemma lift_comp :
    (r.lift hM).comp (Algebra.algHom k B (Localization M)) = r := by
  refine Reading.ext rfl (funext fun n => AlgHom.ext fun b => ?_)
  exact lift_eval hM n b

lemma OK.lift [m.Regular] (hr : r.OK m) : (r.lift hM).OK m := by
  have rat (y : M) (n) : m.rat (Ring.inverse (r.eval n y)) ∧
      m.height (Ring.inverse (r.eval n y)) = m.height (r.eval n y) := by
    have h := hr.rat n y
    obtain ⟨u, e⟩ := hM y.2 n
    rw [← e] at h ⊢
    rw [Ring.inverse_unit]
    exact ⟨Meter.Regular.rat_inv u h, Meter.Regular.height_inv u h⟩
  refine ⟨hr.pos, fun n z => ?_, fun z => ?_⟩
  · obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.surj M z
    rw [lift_eval_of_mul hM h]
    exact Meter.Regular.rat_mul (hr.rat n x) (rat y n).1
  · obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.surj M z
    obtain ⟨a, ha⟩ := hr.bound x
    obtain ⟨b, hb⟩ := hr.bound y
    refine ⟨a + b, fun n => ?_⟩
    rw [lift_eval_of_mul hM h]
    refine (Meter.Regular.height_mul (hr.rat n x) (rat y n).1).trans ?_
    rw [(rat y n).2, lift_weight, add_mul]
    exact add_le_add (ha n) (hb n)

lemma lift_denom_iff_of_mul {z : Localization M} {x : B} {y : M}
    (hz : z * algebraMap B _ y = algebraMap B _ x) :
    z ∈ (r.lift hM).denom ↔ x ∈ r.denom := by
  simp only [denom_iff]
  refine forall_congr' fun n => ?_
  rw [← lift_eval hM n x, ← hz, map_mul, lift_eval]
  exact (Units.isUnit_mul_units _ (hM y.2 n).unit).symm

end lift

/-- Induced map of local rings. -/
def mapLocal (r : Reading k L B) (f : C →ₐ[k] B) : (r.comp f).Local →ₐ[k] r.Local :=
  LocalizationNC.liftAlgHom _ (f := r.inc.comp f)
    (fun x : (r.comp f).denom => IsLocalization.map_units _ (⟨f x, x.2⟩ : r.denom))

@[simp] lemma mapLocal_inc (f : C →ₐ[k] B) (c) :
    r.mapLocal f ((r.comp f).inc c) = r.inc (f c) :=
  LocalizationNC.lift_algebraMap _ _ c

@[simp] lemma localize_weight : r.localize.weight = r.weight := rfl

@[simp] lemma localize_inc (n b) : r.localize.eval n (r.inc b) = r.eval n b :=
  LocalizationNC.lift_algebraMap _ _ b

lemma localize_comp_mapLocal (f : C →ₐ[k] B) :
    r.localize.comp (r.mapLocal f) = (r.comp f).localize := by
  refine Reading.ext rfl (funext fun n =>
    (LocalizationNC.ext_iff (r.comp f).denom).mpr fun c => ?_)
  change r.localize.eval n (r.mapLocal f ((r.comp f).inc c)) =
    (r.comp f).localize.eval n ((r.comp f).inc c)
  simp

@[simp] lemma localize_comp : r.localize.comp r.inc = r := lift_comp le_rfl

@[simp] lemma inc_isUnit_iff (x) : IsUnit (r.inc x) ↔ x ∈ r.denom :=
  ⟨fun hx n => localize_inc (r := r) n x ▸ hx.map (r.localize.eval n), fun hx =>
    IsLocalization.map_units _ (⟨x, hx⟩ : r.denom)⟩

lemma isUnit_of_num {M : Submonoid B} {z : Localization M} {x : B} {y : M}
    (hz : z * algebraMap B _ y = algebraMap B _ x) (hx : x ∈ M) : IsUnit z := by
  have h : IsUnit (algebraMap B (Localization M) x) :=
    IsLocalization.map_units _ (⟨x, hx⟩ : M)
  rw [← hz] at h
  exact isUnit_of_mul_isUnit_left h

@[simp] lemma localize_denom {x} : x ∈ r.localize.denom ↔ IsUnit x := by
  refine ⟨?_, fun h n => h.map _⟩
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj r.denom x
  exact fun hx => isUnit_of_num hz ((lift_denom_iff_of_mul le_rfl hz).mp hx)

namespace OK

variable [m.Regular] (hr : r.OK m)
include hr

lemma localize : r.localize.OK m := hr.lift le_rfl

lemma primitive (n : ℕ) (u : Fin n → B) (hu : Ideal.span (Set.range u) = ⊤) :
    {c : k | (∑ i, c ^ i.val • u i) ∉ r.denom}.Countable := by
  refine (Set.countable_iUnion fun i =>
    Meter.Regular.primitive (r.eval i) (hr.rat i) n u hu).mono ?_
  simp [denom_iff, Set.subset_def]

variable {L' : Type} [Ring L'] [Algebra k L']
  {m' : Meter k L'} [m'.Regular] {r' : Reading k L' B}

lemma manyUnits_of_saturated (hr' : r'.OK m')
    (h : ∀ x, x ∈ r.denom → x ∈ r'.denom → IsUnit x) : Trop.ManyUnits k B := by
  let := Meter.Regular.uncountable m
  intro n u hu hfin
  refine Set.not_countable_univ (α := k) ((hfin.countable.union
    ((hr.primitive n u hu).union (hr'.primitive n u hu))).mono ?_)
  simp only [Set.subset_def, Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq,
    true_implies, or_iff_not_imp_right, not_not]
  tauto

lemma manyUnits : Trop.ManyUnits k r.Local :=
  hr.localize.manyUnits_of_saturated hr.localize fun _ hx _ => localize_denom.mp hx

lemma manyUnits_joint (hr' : r'.OK m') :
    Trop.ManyUnits k (Localization (r.denom ⊓ r'.denom)) := by
  refine (hr.lift inf_le_left).manyUnits_of_saturated (hr'.lift inf_le_right)
    (fun x hx hx' => ?_)
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (r.denom ⊓ r'.denom) x
  rw [lift_denom_iff_of_mul _ hz] at hx hx'
  exact isUnit_of_num hz ⟨hx, hx'⟩

end OK

/-! ## Ultracosts -/

lemma tendsto_ultralim {x : ℕ → ℝ} {a b : ℝ} (hl : ∀ n, a ≤ x n) (hu : ∀ n, x n ≤ b) :
    Tendsto x (hyperfilter ℕ) (𝓝 (ultralim x)) := by
  have h : Set.Icc a b ∈ (Ultrafilter.map x (hyperfilter ℕ)).toFilter :=
    show ∀ᶠ n in (hyperfilter ℕ).toFilter, x n ∈ _ from
      Eventually.of_forall fun n ↦ ⟨hl n, hu n⟩
  obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨c, hc⟩

variable (fee : L → ℝ)

@[simp] lemma cost_fixed (f : B →ₐ[k] L) (x) : (fixed f).cost fee x = fee (f x) := by
  simp [cost, ultralim]
  exact tendsto_const_nhds.limUnder_eq

@[simp] lemma cost_comp (f : C →ₐ[k] B) (x) :
    (r.comp f).cost fee x = r.cost fee (f x) := rfl

@[simp] lemma dyadic_comp (f : C →ₐ[k] B) (x) :
    (r.comp f).dyadic fee x = r.dyadic fee (f x) := by ext; simp [dyadic]

namespace OK

variable [m.Carries fee] (hr : r.OK m)
include hr

lemma tendsto_cost (x) :
    Tendsto (fun n => fee (r.eval n x) / r.weight n)
      (hyperfilter ℕ) (𝓝 (r.cost fee x)) := by
  obtain ⟨c, hc⟩ := hr.bound x
  apply tendsto_ultralim (a := 0) (b := c)
  · exact fun n => div_nonneg (Meter.Carries.nonneg (hr.rat n x)) (hr.pos n).le
  · exact fun n => (div_le_iff₀ (hr.pos n)).mpr
      ((Meter.Carries.le (hr.rat n x)).trans (hc n))

lemma cost_nonneg (x) : 0 ≤ r.cost fee x :=
  ge_of_tendsto' (hr.tendsto_cost fee x) fun n =>
    div_nonneg (Meter.Carries.nonneg (hr.rat n x)) (hr.pos n).le

lemma cost_mul (x y) : r.cost fee (x * y) ≤ r.cost fee x + r.cost fee y := by
  apply le_of_tendsto_of_tendsto' (hr.tendsto_cost fee (x * y))
    ((hr.tendsto_cost fee x).add (hr.tendsto_cost fee y))
  intro n
  rw [map_mul, ← add_div]
  exact div_le_div_of_nonneg_right (Meter.Carries.mul (hr.rat n x) (hr.rat n y)) (hr.pos n).le

omit hr in
private lemma dyadic_anti {a : ℕ → ℝ} (ha : ∀ n, a (n + n) ≤ a n + a n) :
    Antitone (fun j : ℕ => a (2 ^ j) / 2 ^ j) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [pow_succ, mul_two, pow_succ', ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two] using ha (2 ^ j)

lemma antitone_dyadic (x) : Antitone (r.dyadic fee x) :=
  dyadic_anti (a := fun j => r.cost fee (x ^ j)) fun j =>
    pow_add x j j ▸ hr.cost_mul fee (x ^ j) (x ^ j)

lemma antitone_eval (x : B) (n) :
    Antitone (fun j : ℕ => fee (r.eval n (x ^ (2 ^ j))) / r.weight n / 2 ^ j) := by
  refine dyadic_anti (a := fun i => fee (r.eval n (x ^ i)) / r.weight n) ?_
  intro i
  rw [pow_add, map_mul, ← add_div]
  exact div_le_div_of_nonneg_right
    (Meter.Carries.mul (hr.rat n _) (hr.rat n _)) (hr.pos n).le

variable {fee} {x : B} {a : ℝ} (ha : Tendsto (r.dyadic fee x) atTop (𝓝 a))
include ha

lemma tendsto_pow :
    Tendsto (fun n : ℕ => r.cost fee (x ^ n) / n) atTop (𝓝 a) ∧
      ∀ n : ℕ, n ≠ 0 → a ≤ r.cost fee (x ^ n) / n := by
  have g : Subadditive (fun n => r.cost fee (x ^ n)) := by
    intro i j
    simp only [pow_add]
    exact hr.cost_mul fee _ _
  have h : BddBelow (Set.range fun n : ℕ => r.cost fee (x ^ n) / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hr.cost_nonneg fee _) (Nat.cast_nonneg _)⟩
  have hh : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
    tendsto_atTop_mono (fun _ => (Nat.lt_two_pow_self).le) tendsto_id
  have hd : Tendsto (r.dyadic fee x) atTop (𝓝 g.lim) := by
    unfold dyadic
    simpa [Function.comp_def] using (g.tendsto_lim h).comp hh
  rw [tendsto_nhds_unique ha hd]
  exact ⟨g.tendsto_lim h, fun n => g.lim_le_div h⟩

/-- If the n'th dyadic value at the n'th evaluation is bounded below by b, so is
the stable cost. Used to get *uniform* bounds by contradiction. -/
lemma lower_codiagonal (b : ℝ)
    (hb : ∀ n, b ≤ fee (r.eval n (x ^ (2 ^ n))) / r.weight n / 2 ^ n) :
    b ≤ a := by
  refine ge_of_tendsto' ha fun j => ?_
  unfold dyadic
  apply ge_of_tendsto ((hr.tendsto_cost fee _).div_const _)
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with n hn
  exact (hb n).trans (hr.antitone_eval fee x n hn)

end OK
end OAI.NumberTheory.Langlands.FundamentalCurve.Reading
