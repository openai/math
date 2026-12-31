module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Price
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Unique
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Pair
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The canonical pricing functional

For a fee carried by a regular meter, the functional `beta` always prices good
readings, is unique in case of many units, is natural, and respects addition of
fees. The price by height vanishes on principals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open Filter Topology

variable {k L B C : Type} [Field k] [Ring L] [Algebra k L]
  [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
  {m : Meter k L} {r : Reading k L B}

lemma Prices.unique {fee} {a a'} (ha : r.Prices fee a) (ha' : r.Prices fee a')
    (h : Trop.ManyUnits k B) : a = a' :=
  DFunLike.ext _ _ (h.unique _ _ fun u =>
    tendsto_nhds_unique (ha _ u.isUnit) (ha' _ u.isUnit))

/-- Precompose a functional by `Trop.map`. -/
def comap (a : Trop k B →+o ℝ) (f : C →ₐ[k] B) : Trop k C →+o ℝ :=
  a.comp { (Trop.map f).toAddMonoidHom with monotone' := Trop.map_mono _ }

lemma Prices.comp {fee a} (ha : r.Prices fee a) (f : C →ₐ[k] B) :
    (r.comp f).Prices fee (comap a f) := by
  intro x hx
  change Tendsto _ _ (𝓝 (a (Trop.map f (Trop.pair k x))))
  rw [Trop.map_pair, dyadic_comp]
  exact ha _ (hx.map _)

namespace OK

variable (hr : r.OK m)
include hr

section
variable (fee : L → ℝ) [m.Carries fee]

lemma prices_aPrice : r.Prices fee (r.aPrice fee) := by
  have h : ∃ a, r.Prices fee a := Meter.Carries.exists_price r hr
  rw [aPrice, dite_eq_left h]
  exact h.choose_spec

variable [m.Regular]

lemma prices_beta : r.Prices fee (r.beta fee) := by
  have h := (hr.localize.prices_aPrice fee).comp r.inc
  rw [localize_comp] at h
  exact h

lemma beta_comp (f : C →ₐ[k] B) (D) :
    (r.comp f).beta fee D = r.beta fee (Trop.map f D) := by
  have h := (hr.localize.prices_aPrice fee).comp (r.mapLocal f)
  rw [localize_comp_mapLocal] at h
  change (r.comp f).localize.aPrice fee (Trop.map (r.comp f).inc D) =
    r.localize.aPrice fee (Trop.map r.inc (Trop.map f D))
  rw [((hr.comp f).localize.prices_aPrice fee).unique h (hr.comp f).manyUnits]
  change r.localize.aPrice fee (Trop.map (r.mapLocal f) (Trop.map _ D)) = _
  rw [← Trop.map_comp, ← Trop.map_comp]
  congr 3
  exact AlgHom.ext (mapLocal_inc f)

lemma beta_inc (D) :
    r.localize.beta fee (Trop.map r.inc D) = r.beta fee D := by
  rw [← hr.localize.beta_comp, localize_comp]

lemma tendsto_beta {x} (hx : x ∈ r.denom) :
    Tendsto (r.dyadic fee x) atTop (𝓝 (r.beta fee (Trop.pair k x))) := by
  have h := hr.localize.prices_beta fee _ ((inc_isUnit_iff _).mpr hx)
  rw [← dyadic_comp, localize_comp, ← Trop.map_pair, hr.beta_inc] at h
  exact h

lemma tendsto_pow_beta {x} (hx : x ∈ r.denom) :
    Tendsto (fun n : ℕ => r.cost fee (x ^ n) / n)
      atTop (𝓝 (r.beta fee (Trop.pair k x))) :=
  (hr.tendsto_pow (hr.tendsto_beta fee hx)).1

lemma beta_pair_le {x} (hx : x ∈ r.denom) :
    r.beta fee (Trop.pair k x) ≤ r.cost fee x := by
  simpa using (hr.tendsto_pow (hr.tendsto_beta fee hx)).2 1 one_ne_zero

end

variable [m.Regular]

section

variable (f g h : L → ℝ) [m.Carries f] [m.Carries g] [m.Carries h]
  (e : ∀ x, m.rat x → f x + g x = h x)
include e

omit [m.Regular] in
lemma cost_add (x) : r.cost f x + r.cost g x = r.cost h x := by
  refine tendsto_nhds_unique ?_ (hr.tendsto_cost h x)
  refine ((hr.tendsto_cost f x).add (hr.tendsto_cost g x)).congr
    (fun n => ?_)
  rw [← e _ (hr.rat n x), add_div]

lemma prices_add : r.Prices h (r.beta f + r.beta g) := by
  intro x hx
  refine ((hr.prices_beta f x hx).add (hr.prices_beta g x hx)).congr
    (fun n => ?_)
  simp [dyadic, ← hr.cost_add f g h e, add_div]

lemma beta_add (D) : r.beta f D + r.beta g D = r.beta h D := by
  rw [← hr.beta_inc, ← hr.beta_inc g, ← hr.beta_inc h,
    ← (hr.localize.prices_add f g h e).unique (hr.localize.prices_beta h) hr.manyUnits]
  rfl

end

lemma cost_inv (u : Bˣ) :
    r.cost m.height (↑u⁻¹ : B) = r.cost m.height u := by
  unfold cost
  congr 1
  ext n
  congr 1
  let v := Units.map (r.eval n).toMonoidHom u
  change m.height (Units.map (r.eval n).toMonoidHom u⁻¹) = m.height v
  rw [map_inv]
  exact Meter.Regular.height_inv v (hr.rat n u)

variable [m.Carries m.height]

lemma beta_prin (u) : r.beta m.height (Trop.prin k u) = 0 := by
  rw [Trop.prin_eq_sub, map_sub, sub_eq_zero]
  refine tendsto_nhds_unique ?_ (hr.prices_beta m.height _ (Units.isUnit _))
  refine (hr.prices_beta m.height _ u.isUnit).congr (fun n => ?_)
  simp only [dyadic, ← Units.val_pow_eq_pow_val, inv_pow, hr.cost_inv]

lemma price_eq (D) : r.price m D = r.beta m.height D := by
  rw [price, dite_eq_left hr.beta_prin]
  rfl

lemma price_comp (f : C →ₐ[k] B) (D) :
    (r.comp f).price m D = r.price m (Trop.map f D) := by
  rw [(hr.comp f).price_eq, hr.price_eq, hr.beta_comp]

lemma price_inc (D) :
    r.localize.price m (Trop.map r.inc D) = r.price m D := by
  rw [← hr.localize.price_comp, localize_comp]

end OK

namespace OK

variable [m.Regular] (hr : r.OK m)
include hr

lemma translate (x : B) : ∃ c : k, x + algebraMap k B c ∈ r.denom := by
  let u : Fin 2 → B := fun i => if i = 0 then x else 1
  have hu : Ideal.span (Set.range u) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨1, by simp [u]⟩)
  let := Meter.Regular.uncountable m
  by_contra! h
  refine Set.not_countable_univ (α := k) ((hr.primitive 2 u hu).mono (fun c _ => ?_))
  simpa [u, Fin.sum_univ_two, Algebra.smul_def] using h c

lemma beta_pair_le_of_translate (fee : L → ℝ) [m.Carries fee]
    (h : ∀ x, m.rat x → ∀ c : k, fee (x + algebraMap k L c) = fee x)
    (x : B) : r.beta fee (Trop.pair k x) ≤ r.cost fee x := by
  obtain ⟨c, hc⟩ := hr.translate x
  rw [← Trop.pair_add_algebraMap _ x c]
  refine (hr.beta_pair_le fee hc).trans (le_of_eq ?_)
  unfold cost
  congr 1
  ext n
  rw [map_add, AlgHom.commutes, h _ (hr.rat n x)]

end OK

/-! ## Comparing pricing functionals -/

variable {L' : Type} [Ring L'] [Algebra k L']
  {m' : Meter k L'} {r' : Reading k L' B}
  {fee : L → ℝ} {fee' : L' → ℝ} {c : ℝ}

/-- Scaling relationship. We ask for scaling on the maximal common localization,
so that this will also relate elliptic heights. -/
def Scales (r : Reading k L B) (fee : L → ℝ) (r' : Reading k L' B)
    (fee' : L' → ℝ) (c : ℝ) : Prop :=
  ∀ D : Trop k (Localization (r.denom ⊓ r'.denom)),
    (r.lift inf_le_left).beta fee D = c * (r'.lift inf_le_right).beta fee' D

variable [m.Regular] [m'.Regular] [m.Carries fee] [m'.Carries fee']
  (hr : r.OK m) (hr' : r'.OK m')
include hr hr'

lemma Scales.beta (h : r.Scales fee r' fee' c) (D) :
    r.beta fee D = c * r'.beta fee' D := by
  have e := h (Trop.map (Algebra.algHom k _ _) D)
  rwa [← (hr.lift _).beta_comp, ← (hr'.lift _).beta_comp, lift_comp, lift_comp] at e

namespace OK

lemma beta_of_coarse (hc : 0 ≤ c) (hB : Trop.ManyUnits k B) (d : ℝ)
    (h : ∀ x, |r.cost fee x - c * r'.cost fee' x| ≤ d) (D) :
    r.beta fee D = c * r'.beta fee' D := by
  let a : Trop k B →+o ℝ :=
    { toFun := fun D => c * r'.beta fee' D
      map_zero' := by simp
      map_add' := fun _ _ => by simp [mul_add]
      monotone' := fun _ _ h => mul_le_mul_of_nonneg_left
        (OrderHomClass.monotone (r'.beta fee') h) hc }
  refine hB.unique _ a (fun u => ?_) D
  have hu : (u : B) ∈ r.denom := fun _ => u.isUnit.map _
  have hu' : (u : B) ∈ r'.denom := fun _ => u.isUnit.map _
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  refine le_of_tendsto_of_tendsto'
    ((hr.tendsto_pow_beta fee hu).sub ((hr'.tendsto_pow_beta fee' hu').const_mul c)).abs
    (tendsto_const_div_atTop_nhds_zero_nat d) ?_
  intro n
  rw [← mul_div_assoc, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h _) (Nat.cast_nonneg _)

lemma scales_of_coarse (hc : 0 ≤ c) (d : ℝ)
    (h : ∀ z : Localization (r.denom ⊓ r'.denom),
      |(r.lift inf_le_left).cost fee z - c * (r'.lift inf_le_right).cost fee' z| ≤ d) :
    r.Scales fee r' fee' c :=
  (hr.lift _).beta_of_coarse (hr'.lift _) hc (hr.manyUnits_joint hr') d h

lemma scales_of_bound (hc : 0 ≤ c) {t : ℕ → ℝ}
    (ht : Tendsto t (hyperfilter ℕ) (𝓝 c)) (d : ℝ)
    (h : ∀ n x y, IsUnit (r.eval n y) → IsUnit (r'.eval n y) →
      |fee (r.eval n x * Ring.inverse (r.eval n y)) / r.weight n -
      t n * (fee' (r'.eval n x * Ring.inverse (r'.eval n y)) / r'.weight n)| ≤ d) :
    r.Scales fee r' fee' c := by
  refine hr.scales_of_coarse hr' hc d ?_
  intro z
  refine le_of_tendsto'
    (((hr.lift _).tendsto_cost fee z).sub (ht.mul ((hr'.lift _).tendsto_cost fee' z))).abs ?_
  intro n
  obtain ⟨⟨x, y⟩, hz⟩ := IsLocalization.surj (r.denom ⊓ r'.denom) z
  rw [lift_eval_of_mul _ hz, lift_eval_of_mul _ hz]
  exact h n x y (y.2.1 n) (y.2.2 n)

lemma scales_of_eq (hc : 0 ≤ c) {t : ℕ → ℝ}
    (ht : Tendsto t (hyperfilter ℕ) (𝓝 c))
    (h : ∀ n x y, IsUnit (r.eval n y) → IsUnit (r'.eval n y) →
      fee (r.eval n x * Ring.inverse (r.eval n y)) / r.weight n =
      t n * (fee' (r'.eval n x * Ring.inverse (r'.eval n y)) / r'.weight n)) :
    r.Scales fee r' fee' c :=
  hr.scales_of_bound hr' hc ht 0 fun n x y hy hy' => by
    rw [h n x y hy hy', sub_self, abs_zero]

end OK

omit hr hr' in
lemma scales_fixed {f : B →ₐ[k] L} {f' : B →ₐ[k] L'}
    (hf : ∀ x, m.rat (f x)) (hf' : ∀ x, m'.rat (f' x)) (hc : 0 ≤ c) (d : ℝ)
    (h : ∀ x y, IsUnit (f y) → IsUnit (f' y) →
      |fee (f x * Ring.inverse (f y)) - c * fee' (f' x * Ring.inverse (f' y))| ≤ d) :
    (fixed f).Scales fee (fixed f') fee' c :=
  (ok_fixed hf).scales_of_bound (ok_fixed hf') hc tendsto_const_nhds d
    fun _ x y hy hy' => by simpa using h x y hy hy'

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading
