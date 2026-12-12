module

public import OAI.NumberTheory.Vojta.Geometry.Boundary.LogarithmicJacobian
public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerCriterion
import OAI.NumberTheory.Vojta.Geometry.Boundary.IntegralBound
import OAI.NumberTheory.Vojta.Geometry.Boundary.AuxiliaryCoordinates
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# Bounds with full and truncated costs

From the integer case, use denominator auxiliaries to get the bound
with full costs for arbitrary rational coordinates. Then use one
well-chosen auxiliary to absorb high contacts, truncating the cost.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

variable {S I A : Type} [Fintype I] [DecidableEq I] {μ : Scale S} (M : Menu μ I A)

/-! ## Denominators -/

namespace Denominator

variable [DecidableEq A]

/-- Each coordinate in the menu is paired with one auxiliary,
namely a denominator. A chart gets numerator and denominator for
each of its own coordinates; for coordinates from other charts,
it gets denominator OR numerator. -/
def expand : M.Expansion (A × I) (A × I → Bool) where
  key p i := (p.1, i)
  n _ _ := 1
  w p j := if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1
  w_ne p j := by
    split
    · exact M.y_ne _ _
    · rw [map_one]; exact one_ne_zero
  w_mem p j := by
    split
    · exact M.y_mem _ _
    · rw [map_one]; exact M.ground.one_mem
  w_mod p j := by
    split
    · exact M.moderate _ _
    · exact Scale.moderate_one


variable (r : A × I → S → ℚ)

lemma right (p j s) :
    (expand M).coords r p (.inr j) s =
      if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 s * r j s else r j s := by
  change ((if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1) * r j) s = _
  split
  · rfl
  · rw [one_mul]

lemma own (p i s) : (expand M).coords r p (.inr (p.1, i)) s = r (p.1, i) s := by
  simp [right]

lemma left (p i s) :
    (expand M).coords r p (.inl i) s = M.y p.1 i s * r (p.1, i) s := by
  change (M.y p.1 i * (expand M).coords r p (.inr (p.1, i)) ^ (1 : ℤ)) s = _
  rw [zpow_one, Pi.mul_apply, own]

lemma pair (v : Place ℚ) {x d : ℚ} (hx : x ≠ 0) (hd : d ≠ 0)
    (he : logv v d = -max (logv v x) 0) :
    |logv v (x * d)| + |logv v d| = |logv v x| := by
  rw [logv_mul v hx hd, he]
  rcases le_total (logv v x) 0 with h | h
  · rw [max_eq_right h, neg_zero, add_zero, abs_zero, add_zero]
  · rw [max_eq_left h, add_neg_cancel, abs_zero, zero_add, abs_neg]


lemma choice [Fintype A] {s : S} (hy : ∀ a i, M.y a i s ≠ 0) (hr : ∀ j, r j s ≠ 0)
    (he : ∀ j (v : FinPlace ℚ), logv (.fin v) (r j s) =
      -max (logv (.fin v) (M.y j.1 j.2 s)) 0)
    (v : Place ℚ) (a : A) :
    ∃ b, full v (fun k => (expand M).coords r (a, b) k s) = full v (M.values s a) := by
  cases v with
  | inf => exact ⟨default, rfl⟩
  | fin w =>
    let v := Place.fin w
    let b (j : A × I) := decide (0 ≤ logv v (M.y j.1 j.2 s))
    have hz (j : A × I) (hj : j.1 ≠ a) :
        logv v ((expand M).coords r (a, b) (.inr j) s) = 0 := by
      rw [right]
      dsimp only
      by_cases h : 0 ≤ logv v (M.y j.1 j.2 s)
      · rw [ite_eq_left ⟨hj, decide_eq_true h⟩, logv_mul v (hy _ _) (hr _), he, max_eq_left h,
          add_neg_cancel]
      · rw [ite_eq_right (fun he' => h (of_decide_eq_true he'.2)), he,
          max_eq_right (not_le.mp h).le, neg_zero]

    use b
    rw [full, full, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [left, own]
      exact pair v (hy _ _) (hr _) (he (a, i) w)
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun i _ => abs_eq_zero.mpr (hz (a', i) ha')

end Denominator


open Denominator in
theorem bound_full [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound full := by
  classical
  intro c ε hε
  choose r hr0 hi hh hnum he using fun (j : A × I) s => exists_den (M.y j.1 j.2 s)
  have hr j : μ.Moderate (r j) :=
    Scale.moderate_of_le (M.moderate j.1 j.2) (hh j)
  have hint p k s : IsIntegral ℤ ((expand M).coords r p k s) := by
    cases k with
    | inl i =>
      rw [left]
      exact hnum (p.1, i) s
    | inr j =>
      rw [right]
      split
      · exact hnum j s
      · exact hi j s
  simpa only [zero_mul, add_zero] using
    (expand M).transfer True (fun M' hi' => M'.bound_integral hInt (hi' trivial)) r hr hr0
      (fun _ => ⟨fun _ _ => zero_le_one, hint⟩) c
      (.of_forall (fun s => M.light_gain_full s _)) 0 le_rfl (by
        filter_upwards [M.eventually_ne] with s hy v
        obtain ⟨b, hb⟩ := choice M r hy (fun j => hr0 j s) (fun j => he j s) v (c s v)
        exact ⟨b, by rw [zero_mul, add_zero, hb]⟩)
      hε


/-! ## Truncation -/

namespace Truncate

variable {N : ℤ}

lemma shift (hN : 0 < N) {d m : ℤ} (hd : |d| ≤ m) :
    ∃ n : Set.Icc (-N) N, (|d + n.val * ⌈(m : ℝ) / N⌉| : ℤ) ≤ (m : ℝ) / N := by
  rcases ((abs_nonneg d).trans hd).eq_or_lt with h | hm
  · subst m
    have hd' : d = 0 := abs_nonpos_iff.mp hd
    exact ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩, by simp [hd']⟩
  let k := ⌈(m : ℝ) / N⌉
  have hk : 0 < k := Int.ceil_pos.mpr (by positivity)
  have hmk : m ≤ N * k := by
    have h : (m : ℝ) ≤ N * (k : ℝ) :=
      (div_le_iff₀' (by positivity : 0 < (N : ℝ))).mp (Int.le_ceil _)
    exact_mod_cast h
  refine ⟨⟨-(d / k), neg_le_neg ?_, neg_le.mp ?_⟩, ?_⟩
  · exact Int.ediv_le_of_le_mul hk ((abs_le.mp hd).2.trans hmk)
  · exact Int.le_ediv_of_mul_le hk (by rw [neg_mul]; exact (neg_le_neg hmk).trans (abs_le.mp hd).1)
  · apply le_of_lt
    rw [← Int.lt_ceil]
    change |d + -(d / k) * k| < k
    rw [neg_mul, ← sub_eq_add_neg, ← eq_sub_of_add_eq (Int.emod_add_ediv_mul _ _),
      abs_of_nonneg (Int.emod_nonneg _ hk.ne')]
    exact Int.emod_lt_of_pos _ hk


section

omit [DecidableEq I]

variable (v : FinPlace ℚ) (y : I → ℚ)

def mass : ℤ := ∑ i, |ord v (y i)|

lemma mass_nonneg : 0 ≤ mass v y := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma full_mass : full (.fin v) y = mass v y * step v := by
  simp only [full, logv_fin, abs_neg, abs_mul, abs_of_pos (step_pos v),
    mass, Int.cast_sum, Int.cast_abs, Finset.sum_mul]

def k (N : ℤ) (v : FinPlace ℚ) (y : I → ℚ) : ℤ := ⌈(mass v y : ℝ) / N⌉

def fee (N : ℤ) (v : Place ℚ) (y : I → ℚ) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin v => k N v y * step v

lemma fee_nonneg (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : 0 ≤ fee N v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : 0 ≤ k N v y := Int.ceil_nonneg (by positivity)
    rw [fee]
    exact mul_nonneg (by positivity) (step_pos v).le


lemma fee_le_full (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : fee N v y ≤ full v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : k N v y ≤ mass v y :=
      Int.ceil_le.mpr (div_le_self (by positivity)
        (by exact_mod_cast (show 1 ≤ N from hN)))
    rw [fee, full_mass]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (step_pos v).le

lemma fee_le_charge_add :
    fee N (.fin v) y ≤ charge (.fin v) y + full (.fin v) y / N := by
  rw [charge]
  split
  · rename_i h
    have hf : full (.fin v) y = 0 := by simp [full, logv, h]
    have hm : mass v y = 0 := by
      simpa [full_mass, (step_pos v).ne'] using hf
    simp [fee, k, hm, hf]
  · rw [fee, full_mass]
    refine (mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le (step_pos v).le).trans ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div, add_comm]; exact le_rfl


lemma exists_shift (hN : 0 < N) {d : ℚ} (hd : d ≠ 0)
    (he : logv (.fin v) d = - fee N (.fin v) y) (i : I) (hi : y i ≠ 0) :
    ∃ n : Set.Icc (-N) N, |logv (.fin v) (y i * d ^ n.val)| ≤ full (.fin v) y / N := by
  have hm : |ord v (y i)| ≤ mass v y :=
    Finset.single_le_sum (f := fun i => |ord v (y i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ := shift hN hm
  use n
  push_cast at hn
  rw [logv_mul _ hi (zpow_ne_zero _ hd), logv_zpow, he, logv_fin, fee, mul_neg,
    ← mul_assoc, ← neg_add, abs_neg, ← add_mul, abs_mul, abs_of_pos (step_pos v),
    full_mass, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hn (step_pos v).le

end


def expand (N : ℤ) : M.Expansion Unit (I → Set.Icc (-N) N) where
  key _ _ := ()
  n p i := p.2 i
  w _ _ := 1
  w_ne _ _ := by rw [map_one]; exact one_ne_zero
  w_mem _ _ := by rw [map_one]; exact M.ground.one_mem
  w_mod _ _ := Scale.moderate_one


lemma choice (hN : 0 < N) {r : S → ℚ} {s : S} {a : A} (hy : ∀ i, M.y a i s ≠ 0)
    (hr : r s ≠ 0) (v : Place ℚ)
    (he : ∀ w : FinPlace ℚ, v = .fin w → logv v (r s) = - fee N v (M.values s a)) :
    ∃ b, full v (fun k => (expand M N).coords (fun _ => r) (a, b) k s) ≤
      charge v (M.values s a) + ((Fintype.card I + 1 : ℝ)/N) * full v (M.values s a) := by
  cases v with
  | inf =>
    refine ⟨fun _ => ⟨0, neg_nonpos.mpr hN.le, hN.le⟩, ?_⟩
    simp [full, charge]
  | fin w =>
    let v := Place.fin w
    let y := M.values s a
    choose b hb using fun i => exists_shift w y hN hr (he w rfl) i (hy i)
    use b
    have hb' :
        (∑ i, |logv v (y i * r s ^ (b i).val)|) ≤ Fintype.card I * (full v y / N) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

    have hd : |logv v (r s)| ≤ charge v y + full v y / N := by
      rw [he w rfl, abs_neg, abs_of_nonneg (fee_nonneg hN ..)]
      exact fee_le_charge_add _ _
    rw [full, Fintype.sum_sum_type]
    simp only [expand, Expansion.coords, Expansion.z, Sum.elim_inl, Sum.elim_inr, one_mul,
      Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Fintype.sum_unique]
    refine (add_le_add hb' hd).trans ?_
    change _ ≤ charge v y + _ * full v y
    exact le_of_eq (by ring)


lemma auxiliary [Fintype A] (hN : 0 < N) (s : S) (c : Place ℚ → A) :
    ∃ d : ℚ, d ≠ 0 ∧ height d ≤ M.total s ∧
      ∀ v : FinPlace ℚ, logv (.fin v) d = - fee N (.fin v) (M.values s (c (.fin v))) := by
  let f v := fee N v (M.values s (c v))
  have hf0 v : 0 ≤ f v := fee_nonneg hN _ _
  have hf v : f v ≤ full v (M.values s (c v)) := fee_le_full hN _ _
  have hL := light_choice c (fun a => light_full (M.values s a))
  have hl : Light f := light_squeeze light_zero hL hf0 hf
  obtain ⟨d, hd, -, hh, he⟩ := exists_prescribed hl hf0
    (fun v => ⟨k N v (M.values s (c (.fin v))), rfl⟩)
  exact ⟨d, hd, (hh.trans (hl.hasMean.le hL.hasMean hf)).trans (mean_full_le _ c), he⟩

end Truncate


open Truncate

/-- The bound with truncated cost. -/
theorem bound_charge [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound charge := by
  intro c ε hε
  -- absorb the loss δ = (n+1)/N
  obtain ⟨C, hC, htot⟩ := Scale.big_bound M.total_big
  obtain ⟨N, h⟩ := exists_int_gt (((Fintype.card I : ℝ) + 1) * C / (ε / 2))
  have hN' : 0 < (N : ℝ) := lt_trans (by positivity) h
  have hN : 0 < N := by exact_mod_cast hN'
  let δ := ((Fintype.card I : ℝ) + 1) / N
  have hδ : δ * C ≤ ε / 2 := by
    unfold δ
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' hN').mpr ((div_le_iff₀ (half_pos hε)).mp h.le)
  have hδ0 : 0 ≤ δ := by unfold δ; positivity

  choose r hr0 hh he using fun s => auxiliary M hN s (c s)
  have hr := Scale.moderate_of_le M.total_big hh
  have hL : ∀ᶠ s in μ.l, Light (M.gain charge s (c s)) :=
    M.eventually_ne.mono fun _ hy => M.light_gain_charge hy _
  have : Nonempty (Set.Icc (-N) N) := ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩⟩

  have hbound := (expand M N).transfer False (fun M' _ => M'.bound_full hInt)
    (fun _ => r) (fun _ => hr) (fun _ => hr0) False.elim c hL δ hδ0 (by
      filter_upwards [M.eventually_ne] with s hy v
      exact choice M hN (hy _) (hr0 s) v (by rintro w rfl; exact he s w)) (half_pos hε)
  filter_upwards [hbound, htot, μ.nonneg] with s hb hs h0
  have hloss : δ * M.total s ≤ ε / 2 * μ.H s := by
    refine (mul_le_mul_of_nonneg_left hs hδ0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ h0
  exact hb.trans ((add_le_add le_rfl hloss).trans (by rw [← add_mul, add_halves]))

end OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

/-! ## Formulation on purely transcendental fields -/

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open Filter OAI.NumberTheory.Transcendence.Arith

variable {S E I : Type} {μ : Scale S}
    [Field E] [Algebra ℚ E] [Fintype I] [DecidableEq I]

lemma det_ne (b : Module.Basis I E Ω[E⁄ℚ]) {x : I → E} (hx : AlgebraicIndependent ℚ x) :
    b.det (fun i => dlog ℚ (x i)) ≠ 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have h : LinearIndependent E (fun i => dlog ℚ (x i)) :=
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hx).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (hx.ne_zero i)))
  rw [b.det_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact h.map' b.equivFun.toLinearMap b.equivFun.ker


lemma det_directions (φ : E →+* μ.K) (b : Module.Basis I E Ω[E⁄ℚ]) :
    ∃ D : I → Derivation ℚ μ.K μ.K, ∀ y : I → E,
      φ (b.det (fun i => dlog ℚ (y i))) = jac D (fun i => φ (y i)) := by
  let := φ.toAlgebra
  have : IsScalarTower ℚ E μ.K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let d i := (b.coord i).compDer (KaehlerDifferential.D ℚ E)
  have h : AlgebraicIndependent E (0 : Empty → μ.K) := algebraicIndependent_empty_type
  choose D hd _ using fun i =>
    OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation h (d i) 0
  refine ⟨D, fun y => ?_⟩
  rw [b.det_apply, φ.map_det, jac]
  congr 1
  ext i j
  change φ (b.coord i (dlog ℚ (y j))) = D i (φ (y j)) / φ (y j)
  have he : D i (φ (y j)) = φ (b.coord i (KaehlerDifferential.D ℚ E (y j))) :=
    hd i (y j)
  rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, he, div_eq_inv_mul]


lemma Menu.Bound.uniform {A : Type} [Nonempty A] {M : Menu μ I A}
    {cost} (hb : M.Bound cost) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, ∀ c, Gauge.mean (M.gain cost s c) ≤ ε * μ.H s := by
  let P s c := Gauge.mean (M.gain cost s c) ≤ ε * μ.H s
  let c s := Classical.epsilon (fun d => ¬ P s d)
  filter_upwards [hb c hε] with s hs d
  by_contra hd
  exact Classical.epsilon_spec (p := fun d => ¬ P s d) ⟨d, hd⟩ hs

omit [Fintype I] [DecidableEq I] in
lemma generated (φ : E →+* μ.K) {x : I → E}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (z : E) :
    φ z ∈ IntermediateField.adjoin ℚ (Set.range fun i => φ (x i)) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun i => φ (x i))
  have h : ⊤ ≤ F.comap φ.toRatAlgHom := by
    rw [← hx, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change φ (x i) ∈ F
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  exact h (show z ∈ (⊤ : IntermediateField ℚ E) from trivial)


/-- From the integer Jacobian bound to the rational log Jacobian bound
with truncated cost. -/
public theorem rational (hInt : Jacobian.IntegerJacobianBound) : RationalLogJacobianBound := by
  intro S u H hH E _ _ φ ev hφ hmod I _ _ x hx hgen b A _ _ y j hj hj0 ε hε
  have heq : j = _ := funext hj
  subst j
  let μ : Scale S := ⟨u, H, hH⟩
  let f : E →+* μ.K := φ
  have hf z : μ.q (ev z) = f z := (hφ z).symm
  obtain ⟨D, hd⟩ := det_directions f b
  let y' (a : Option A) := a.elim x y
  let M : Menu μ I (Option A) := {
    D := D
    y := fun a i => ev (y' a i)
    j := fun a => ev (b.det (fun i => dlog ℚ (y' a i)))
    jacobian a := by simp only [hf]; exact hd (y' a)
    j_ne a := by
      rw [hf]
      apply (map_ne_zero _).mpr
      cases a with
      | none => exact det_ne b hx
      | some a => exact hj0 a
    moderate _ _ := Scale.moderate_of_bound (hmod _)
    base := none
    generates a i := by simp only [hf]; exact generated f hgen _
  }
  filter_upwards [(M.bound_charge hInt).uniform hε] with s hs c
  have h := hs (fun v => some (c v))
  simp only [Gauge.mean_place, Place.rat_weight, one_mul] at h
  exact h

end OAI.NumberTheory.Vojta.Geometry.Boundary
