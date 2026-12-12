module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GlobalCost
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateTensor
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalDeterminant
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.EtaleOrbits

/-!
# Local computation at a spot

Apply the local dlog determinant estimates to conjugate copies
in a GloballyValuedField limit. Crucially, we use the *actual* step at an arithmetic
place to upgrade a strict determinant estimate for units to a
ramification bound; and invariance of the determinant is used to
round on the right value group (of F rather than N).

* When `τ = 0` this is the fully logarithmic case.
* When `τ > 0` and we are over unmarked primes, use étaleness
  (via unit tests).
* When `τ > 0` and we are over marked primes, there is an
  invariant uniformizer (given by the marker). This is where
  `det_discrete` applies.

In all cases we get the bound charged by the limit price;
see `Witness.spot_bound`.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Topology OAI.NumberTheory.Transcendence.Arith

local notation "primeStep" => ArithmeticLimit.step

section Stage

variable {K I : Type} [Field K] [NumberField K]

private lemma ram_step : ∀ v : Place K, ram v + step v = primeStep v
  | .inf _ => add_zero _
  | .fin v => ram_add_step v

private lemma price_eq {v : Place K} {r : ℕ} (hm : Real.log (v.abv r) = -primeStep v)
    (x : I → K) :
    price v r x = ram v + penalty v x := by
  apply min_eq_left
  rw [hm, abs_neg, abs_of_nonneg (ArithmeticLimit.step_nonneg v), ← ram_step]
  exact add_le_add le_rfl (penalty_le _ _)

private lemma round_ram {v : Place K} {x : K} (h : Real.log (v.abv x) < primeStep v) :
    Real.log (v.abv x) ≤ ram v := by
  cases v with
  | inf _ => exact h.le
  | fin v =>
    obtain ⟨n, hn : Real.log (v.place.abv x) = n * step v.place⟩ :=
      ArithmeticLimit.ticks_fin v x (step_fin_pos v)
    rw [← ram_step, hn] at h
    rw [hn]
    let m := v.e - 1
    change (n : ℝ) * step v.place < m * step v.place + step v.place at h
    rw [← add_one_mul, mul_lt_mul_iff_left₀ (step_fin_pos v)] at h
    have : n < m + 1 := by exact_mod_cast h
    apply mul_le_mul_of_nonneg_right _ (step_nonneg _)
    exact_mod_cast Int.le_of_lt_add_one this

end Stage

namespace Witness

variable {ι K I : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)
  (ℓ : ArithmeticLimit u H W.N W.φ)
  (v : ℓ.V)

local notation "w" => GloballyValuedField.abs (ArithmeticLimit.G ℓ) v
local notation "τv" => ArithmeticLimit.τ ℓ v
local notation "embL" => algebraMap (Witness.L W) (Witness.E W)

public lemma trivial_rat (q : ℚ) : w (algebraMap ℚ W.E q) ≤ 1 := by
  change w (q : W.E) ≤ 1
  rw [Rat.cast_def, map_div₀, ℓ.trivial_nat _ _ q.den_ne_zero, div_one]
  exact (ℓ.G.nonarch v).apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)

@[expose] public def ball : Set (Derivation ℚ W.L W.L) :=
  {d | ∀ z, (τv = 0 ∨ w (embL z) = 1) → w (embL (d z / z)) ≤ 1}

private lemma ball_integral {d} (hd : d ∈ W.ball ℓ v)
    (z) (hz : w (embL z) ≤ 1) :
    w (extend W.E d (KaehlerDifferential.D ℚ W.E (embL z))) ≤ 1 := by
  rw [extend_D]
  have unit y (hy : w (embL y) = 1) : w (embL (d y)) ≤ 1 := by
    have h := hd y (Or.inr hy)
    rwa [map_div₀, map_div₀, hy, div_one] at h
  rcases hz.eq_or_lt with h|h
  · exact unit z h
  have h1 : w (embL (z + 1)) = 1 := by
    rw [map_add, map_one, (ℓ.G.nonarch v).add_eq_right_of_lt (map_neg_eq_map w), map_one]
    rwa [map_one]
  simpa only [map_add, d.map_one_eq_zero, add_zero] using unit _ h1

private def Clean : Prop :=
  ∀ a, tests (fun g j => W.θ g (x j)) a ≠ 0 → w (tests (fun g j => W.θ g (x j)) a) = 1

private def Marked : Prop :=
  ∀ᶠ z : W.Site in ℓ.spot v, Real.log (z.2.abv (W.r z.1)) = -primeStep z.2

private lemma test_rep (a : W.G × I ⊕ W.G × W.G × I) :
    Ultrafield.mk (fun i => tests (fun g j => W.emb g i (eval (x j) i)) a) =
      W.φ (tests (fun g j => W.θ g (x j)) a) := by
  rcases a with (⟨g, j⟩ | ⟨g, h, j⟩)
  · exact W.rep_θ _ _
  · simp only [tests, map_sub W.φ, ← W.rep_θ, ← map_sub Ultrafield.mk]
    rfl

private lemma dichotomy (hv : 0 < τv) : W.Clean ℓ v ∨ W.Marked ℓ v := by
  refine or_iff_not_imp_left.mpr ?_
  intro h
  unfold Clean at h
  push Not at h
  obtain ⟨a, hne, hbad⟩ := h
  filter_upwards [ℓ.eventual_fin hv, ℓ.eventual_pos v (W.test_rep a) hne,
    ℓ.eventual_nonunit v (W.test_rep a) hbad]
  rintro ⟨i, u⟩ hu hpos hfail
  cases u with
  | inf _ => exact False.elim (hu rfl)
  | fin u =>
    rcases W.marks i u with hm | hm
    · exact False.elim (hfail (hm.2 a ((map_ne_zero _).mp hpos.ne')))
    · rw [Place.abv_fin, hm, Real.log_inv]
      rfl

private lemma uniformizer (hv : 0 < τv) (hm : W.Marked ℓ v) :
    w (embL W.t) = Real.exp (-τv) := by
  have he : Real.log (w (embL W.t)) = -τv := by
    refine tendsto_nhds_unique (ℓ.val_lim v W.marker) ((ℓ.step_lim hv).neg.congr' ?_)
    filter_upwards [hm] with z hz
    simp only [hz, neg_div]
  have hpos : 0 < w (embL W.t) := by
    refine lt_of_le_of_ne ((w).nonneg _) (fun hw => ?_)
    rw [← hw, Real.log_zero] at he
    exact (neg_neg_of_pos hv).ne he.symm
  rw [← he, Real.exp_log hpos]

private lemma powers (hv : 0 < τv) (hm : W.Marked ℓ v)
    (z : W.L) (hz : z ≠ 0) :
    ∃ n : ℤ, w (embL z) = w (embL W.t) ^ n := by
  obtain ⟨n, hn⟩ := ℓ.ticks_rational W.rat v z hv
  refine ⟨-n, ?_⟩
  rw [W.uniformizer ℓ v hv hm]
  apply Real.log_injOn_pos ((w).pos ((map_ne_zero _).mpr hz)) (zpow_pos (Real.exp_pos _) _)
  rw [Real.log_zpow, Real.log_exp, Int.cast_neg, neg_mul_neg, hn]

variable {D : Type} (g : W.G)

section Price

variable [∀ i, NumberField (F i)] {y : D → K} {p : ℝ}

private lemma marked_price (hm : W.Marked ℓ v) :
    ∀ᶠ z : W.Site in ℓ.spot v, Real.log ((W.base g z).abv (W.r z.1)) =
      -primeStep (W.base g z) := by
  filter_upwards [hm] with z hz
  rw [abv_base, map_natCast, hz, base, ArithmeticLimit.step_comap]

private lemma pays_nonunit (hv : 0 < τv) (hm : W.Marked ℓ v)
    (hp : W.Pays ℓ v g y p) {j : D} (hj : w (W.θ g (y j)) ≠ 1) :
    p = τv := by
  refine tendsto_nhds_unique hp ((ℓ.step_lim hv).congr' ?_)
  filter_upwards [W.marked_price ℓ v g hm, ℓ.eventual_nonunit v (W.rep_θ g (y j)) hj]
    with z hz hbad
  have : ¬ ∀ i, (W.base g z).abv (eval (y i) z.1) = 1 := by
    intro he
    exact hbad ((W.abv_base g z _).symm.trans (he j))
  rw [price_eq hz, penalty_of_nonunit this, ram_step, base, ArithmeticLimit.step_comap]

/-- Upgrade a strict bound by rounding on actual value groups.
Invariance is required here under those group elements fixing the
given conjugate field. -/
private lemma pays_round (hv : 0 < τv) (hm : W.Marked ℓ v)
    (hp : W.Pays ℓ v g y p) {a : W.E}
    (ha : ∀ h : W.G, (∀ z, h • W.θ g z = W.θ g z) → h • a = a)
    (hlt : w a < Real.exp τv) :
    w a ≤ Real.exp p := by
  rcases le_or_gt (w a) 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  obtain ⟨b, hb⟩ := W.rel_inv g a ha
  have hl := ℓ.val_lim v hb
  rw [← Real.log_lt_iff_lt_exp h] at hlt
  rw [← Real.log_le_iff_le_exp h]
  apply le_of_tendsto_of_tendsto hl hp
  filter_upwards [hl.eventually_lt (ℓ.step_lim hv) hlt, W.marked_price ℓ v g hm] with z hz hm'
  have hb' : Real.log ((W.base g z).abv (b z.1)) < primeStep (W.base g z) := by
    rw [abv_base, base, ArithmeticLimit.step_comap]
    exact (div_lt_div_iff_of_pos_right (ℓ.scl_pos z)).mp hz
  rw [← abv_base, price_eq hm']
  exact div_le_div_of_nonneg_right
    ((round_ram hb').trans (le_add_of_nonneg_right (penalty_nonneg _ _)))
    (ℓ.scl_pos z).le

end Price

variable [Fintype D] [DecidableEq D]

private lemma clean_bound (hc : W.Clean ℓ v) (hx : ∀ i, x i ≠ 0) (j : D → I)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    w (logdet d (fun k => W.θ g (x (j k)))) ≤ 1 := by
  have unit h i : w (W.θ h (x i)) = 1 :=
    hc (.inl (h, i)) ((map_ne_zero _).mpr (hx i))
  apply DlogIsometry.det_etale w (ℓ.G.nonarch v) W.L _
    (fun i => W.ball_integral ℓ v (hd i)) _ (fun k => unit g (j k))
  intro k
  apply DlogIsometry.orbit_etale w (ℓ.G.nonarch v) W.L W.G (fun z => (W.fixed z).mp)
  · intro h
    rw [W.smul_θ, unit]
  · intro h
    rw [W.smul_θ]
    exact fun hne => hc (.inr (g, h * g, j k)) (sub_ne_zero.mpr hne)

variable [∀ i, NumberField (F i)]

private lemma marked_bound (h : DlogIsometry) (hv : 0 < τv) (hm : W.Marked ℓ v)
    {y : D → K} {p} (hp : W.Pays ℓ v g y p)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    w (logdet d (fun k => W.θ g (y k))) ≤ Real.exp p := by
  have ht := W.uniformizer ℓ v hv hm
  have bounds := DlogIsometry.det_discrete w (ℓ.G.nonarch v) W.L h
    (W.trivial_rat ℓ v) W.t (by rw [ht]; exact Real.exp_pos _)
    (by rw [ht, Real.exp_lt_one_iff, neg_lt_zero]; exact hv)
    (W.powers ℓ v hv hm)
    (fun k => extend W.E (d k))
    (fun k => W.ball_integral ℓ v (hd k))
    (fun k => W.θ g (y k))
  rw [ht, Real.exp_neg, inv_inv] at bounds
  by_cases hu : ∀ k, w (W.θ g (y k)) = 1
  · refine W.pays_round ℓ v g hv hm hp ?_ (bounds.2 hu)
    intro h he
    change conjugate W.fixed h _ = _
    rw [logdet_map]
    exact congrArg (logdet d) (funext fun k => he (y k))
  · obtain ⟨k, hk⟩ := not_forall.mp hu
    rw [W.pays_nonunit ℓ v g hv hm hp hk]
    exact bounds.1

/-- The logarithmic determinant on a conjugate, evaluated on
tuples in the tangent ball, fits under the exponential of the limit price. -/
public lemma spot_bound (h : DlogIsometry) (hx : ∀ i, x i ≠ 0) (j : D → I)
    {p} (hp : W.Pays ℓ v g (fun k => x (j k)) p)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    w (logdet d (fun k => W.θ g (x (j k)))) ≤ Real.exp p := by
  have hnonneg : 1 ≤ Real.exp p :=
    Real.one_le_exp (ge_of_tendsto' hp fun z => div_nonneg (price_nonneg ..) (ℓ.scl_pos z).le)
  rcases (ℓ.τ_nonneg v).eq_or_lt with hv | hv
  · refine le_trans ?_ hnonneg
    apply DlogIsometry.det_log w (ℓ.G.nonarch v) W.L h (W.trivial_rat ℓ v)
    intro k z
    rw [extend_dlog]
    exact hd k z (Or.inl hv.symm)
  · rcases W.dichotomy ℓ v hv with hc | hm
    · exact (W.clean_bound ℓ v g hc hx j d hd).trans hnonneg
    · exact W.marked_bound ℓ v g h hv hm hp d hd

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
