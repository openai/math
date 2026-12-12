module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Crossings
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Independence

/-!
# Activation on coarse blocks

Predict output given blocks through level 0 of the input. The existing
`spot` estimate combines well with `crossings`: ℓ² control for
orthogonal (even operator-norm bounded) matrix, off an event
of exponentially small probability.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Pool
open Arena Matrix WithLp Cube Filter ThermalShift Bond OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable {I : Type} [Fintype I]

variable {g : Matrix I I ℝ} {L : ℝ}

lemma orth_det [DecidableEq I] (h : star g * g = 1) : |g.det| = 1 :=
  CStarRing.norm_of_mem_unitary (det_of_mem_unitary (mem_unitaryGroup_iff'.mpr h))

-- Compare CuspComparison/Lens.spin_of_unitary (complex).
lemma orth_l2 [DecidableEq I] (h : star g * g = 1) : StateSpace.L2Bound 1 g := by
  intro x
  simp only [one_mul, sq]
  change g *ᵥ x ⬝ᵥ (g *ᵥ x) ≤ x ⬝ᵥ x
  nth_rw 1 [← vecMul_transpose]
  rw [← dotProduct_mulVec, mulVec_mulVec,
    show gᵀ * g = 1 by simpa [Matrix.star_eq_conjTranspose] using h,
    one_mulVec]

private lemma euclidean (x : I → ℝ) :
    ‖toLp 2 x‖ = √(∑ i, (x i)^2) := by simp [EuclideanSpace.norm_eq]

private lemma euclidean_le {x : I → ℝ} {r : ℝ} (h : ‖x‖ ≤ r) :
    ‖toLp 2 x‖ ≤ √(Nat.card I) * r := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  simpa [Real.sqrt_eq_rpow, Nat.card_eq_fintype_card] using
    (PiLp.lipschitzWith_toLp 2 (fun _ : I => ℝ)).dist_le_mul x 0

lemma rss_affine (h : StateSpace.L2Bound L g)
    {x y v : I → ℝ} {r b : ℝ} (hv : ‖v‖ ≤ r)
    (he : dist (x - y) (g *ᵥ v) ≤ b) :
    rss x y ≤ √(Nat.card I) * (|L| * r + b) := by
  rw [dist_eq_norm] at he
  calc
    _ = ‖toLp 2 (x - y)‖ := (euclidean _).symm
    _ ≤ ‖toLp 2 (g *ᵥ v)‖ + ‖toLp 2 (x - y - g *ᵥ v)‖ := by
      simpa [← toLp_add] using norm_add_le (toLp 2 (g *ᵥ v)) (toLp 2 (x-y-g *ᵥ v))
    _ ≤ |L| * ‖toLp 2 v‖ + √(Nat.card I) * b := by
      refine add_le_add ?_ (euclidean_le he)
      rw [euclidean, euclidean, ← Real.sqrt_sq_eq_abs L, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (h v)
    _ ≤ _ := by linear_combination |L| * euclidean_le hv

variable [Digit] {n : ℕ}

/-- Square root of a digit. -/
def root (i : ℕ) := √(tick (-(i:ℤ)))

lemma root_pos (i : ℕ) : 0 < root i := Real.sqrt_pos.mpr (tick_pos _)
lemma root_sq (i : ℕ) : (root i)^2 = tick (-(i:ℤ)) := Real.sq_sqrt (tick_pos _).le
lemma root_small (i : ℕ) : root i ≤ 1 := by
  rw [root, Real.sqrt_le_one]
  rw [← tick_zero]
  exact tick_strict.monotone (by omega)

lemma root_decay : Decays root := decay_tick.sqrt
lemma news_decay (c : ℝ) : Decays (fun i => news c (root i)) := root_decay.sqrt.const_mul _

lemma rooms (k : ℤ) (i : ℕ) : ∀ᶠ n in atTop, Rooms n k (root i) := by
  filter_upwards [eventually_ge_atTop k.natAbs,
    decay_tick.clear (mul_pos (tick_pos k) (root_pos i))] with n hn mesh
  exact ⟨by omega, by omega, root_pos i, root_small i, mesh⟩

/-- Exceptional cost vanishes, even with two full labels to send. -/
lemma vanish (I : Type) [Finite I] (i : ℕ) {e : ℕ → ℝ} (he : Decays e) :
    ∀ᶠ n in atTop, ∀ p : ℝ, p ≤ e n → p ≤ root i ∧
      mist p (width (box I n × box I n)) ≤ √(root i) := by
  filter_upwards [he.clear (root_pos i), (decay_mist I he).clear (Real.sqrt_pos.2 (root_pos i))]
    with n hi h p hp
  exact ⟨hp.trans hi, (mist_mono (width_nonneg _) hp le_rfl).trans h⟩

omit [Fintype I] in
lemma eq_through {k : ℤ}
    (lo : -(n:ℤ) ≤ k) (hi : k ≤ n) (x y : box I n) (i : I) :
    blocks k x.xy i = blocks k y.xy i ↔ through k x i = through k y i := by
  rw [through_blocks k lo hi, through_blocks k lo hi,
    Nat.cast_inj, (ZMod.val_injective _).eq_iff]

def corners (x : box I n) : I → ℝ := fun i => (⌊x.xy i⌋ : ℤ)
def motes (x : box I n) : I → ℝ := fun i => Int.fract (x.xy i)

omit [Fintype I] in
lemma corner_block (x : box I n) (i : I) : corners x i = blocks 0 x.xy i := by
  simp [corners, blocks]

omit [Fintype I] in
lemma motes_eq (x : box I n) : motes x = x.xy - corners x := rfl

lemma motes_small (x : box I n) : ‖motes x‖ ≤ 1 := by
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [motes, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

variable {f : (I → ℝ) → I → ℝ}
  {p : Equiv.Perm (box I n)} {K : ℝ}

omit [Fintype I] in
lemma predict_eq (x : box I n) :
    coarsePrediction f x = physical n f (corners x) := by
  have : (tick (n:ℤ))⁻¹ • corners x =
      fun i => ((⌊x.xy i⌋ : ℤ) : ℝ) / tick (n:ℤ) :=
    funext fun i => (div_eq_inv_mul ..).symm
  rw [physical, this]
  rfl

private lemma wide : 1 ≤ tick ((n/2:ℕ):ℤ) := by
  rw [← tick_zero]
  exact tick_strict.monotone (by omega)

private lemma corner_near (x : box I n) : dist x.xy (corners x) ≤ 1 := by
  rw [dist_eq_norm, ← motes_eq]
  exact motes_small x

private lemma stroke_of_spot (x : box I n) (h : spot g f p K x) :
    Stroke g f p K x (corners x) :=
  h _ ((corner_near x).trans wide)

private lemma predict_stroke (x : box I n) (h : Stroke g f p K x (corners x)) :
    dist ((p x).xy - coarsePrediction f x) (g *ᵥ motes x) ≤ K * tick (-(n:ℤ)) := by
  rw [dist_eq_norm, sub_right_comm, ← dist_eq_norm, motes_eq, predict_eq]
  exact h

private lemma forecast_stroke (hl : StateSpace.L2Bound L g) (x : box I n)
    (h : Stroke g f p K x (corners x)) :
    rss (p x).xy (coarsePrediction f x) ≤
      √(Nat.card I) * (|L| + K * tick (-(n:ℤ))) := by
  simpa only [mul_one] using rss_affine hl (motes_small x) (predict_stroke x h)

lemma predict_spot (x : box I n) (h : spot g f p K x) :
    dist ((p x).xy - coarsePrediction f x) (g *ᵥ motes x) ≤ K * tick (-(n:ℤ)) := by
  exact predict_stroke x (stroke_of_spot x h)

lemma predict_rss (hl : StateSpace.L2Bound L g) (x : box I n) (h : spot g f p K x) :
    rss (p x).xy (coarsePrediction f x) ≤
      √(Nat.card I) * (|L| + K * tick (-(n:ℤ))) := by
  exact forecast_stroke hl x (stroke_of_spot x h)

omit [Fintype I] in
lemma predict_read (x y : box I n) (e : through 0 x = through 0 y) :
    coarsePrediction f x = coarsePrediction f y := by
  rw [predict_eq, predict_eq]
  refine congrArg _ (funext fun i => ?_)
  rw [corner_block, corner_block, (eq_through (k := 0) (by omega) (by omega)
    x y i).mpr (congrFun e i)]

def cloud (L : ℝ) (i : ℕ) : ℝ :=
  news (|L| + 1) (root i)

lemma cloud_pos (L : ℝ) (i : ℕ) : 0 < cloud L i := by
  have := root_pos i
  unfold cloud news; positivity

structure Report (L : ℝ) (i : ℕ) (p : Equiv.Perm (box I n))
    (f : (I → ℝ) → I → ℝ) : Prop where
  crossing : ∑ j, (unif _).prob (fun x =>
      blocks i (p x).xy j ≠ blocks i (coarsePrediction f x) j) ≤
    risk (|L| + 1) * Nat.card I * root i
  correction :
    shannon (fun x => blocks i (p x).xy - blocks i (coarsePrediction f x)) ≤
      Nat.card I * cloud L i
  fits : i ≤ n

lemma Report.due_new {i : ℕ} (h : Report L i p f) :
    due (through 0) (fun x => through i (p x)) ≤ Nat.card I * cloud L i := by
  refine (due_via _ ?_).trans h.correction
  intro x y k e
  rw [predict_read x y k, sub_left_inj] at e
  exact funext fun j => (eq_through (by omega) (by exact_mod_cast h.fits) _ _ j).mp (congrFun e j)

open Comb

private lemma outer_core (hl : StateSpace.L2Bound L g) (tn : K * tick (-(n:ℤ)) ≤ 1)
    (i : ℕ) (x : box I n) (hx : ¬ ¬ spot g f p K x) :
    rss (p x).xy (coarsePrediction f x) ≤
      √(Nat.card I) * ((|L| + 1) * (root i)^2 * tick (i:ℤ)) := by
  rw [root_sq, tick_neg, inv_mul_cancel_right₀ (tick_pos _).ne']
  refine (predict_rss hl x (not_not.mp hx)).trans ?_
  gcongr

lemma cut_coarse (I : Type) [Fintype I] [DecidableEq I] (K : ℝ) (i : ℕ) :
    ∀ᶠ n in atTop, ∀ {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)} {s f},
      star g * g = 1 → Tracks K s g f p →
      Cut i (root i) (unif _) (fun x => (p x).xy) (coarsePrediction f) := by
  filter_upwards [rooms i i, (blot_decay I K).clear (pow_pos (root_pos i) 2),
    (decay_tick.const_mul K).clear zero_lt_one] with n r vn tn g p s f ort tr
  exact r.cut p _ (map_unif p) _ (tr.spots.trans vn) fun x h => by
    simpa only [abs_one, one_add_one_eq_two] using outer_core (orth_l2 ort) tn i x h

lemma outer (I : Type) [Fintype I] (K L : ℝ) (i : ℕ) :
    ∀ᶠ n in atTop, ∀ {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)} {s f},
      StateSpace.L2Bound L g → Tracks K s g f p → Report L i p f := by
  filter_upwards [rooms i i, vanish I i (blot_decay I K), (decay_tick.const_mul K).clear zero_lt_one]
    with n rm vn tn g p s f hl tr
  obtain ⟨a,b⟩ := vn _ tr.spots
  have h := crossings p (coarsePrediction f) (map_unif p)
    (fun x => (x,x)) (fun x y e => by simp [show x = y from congrArg Prod.fst e])
    rm (c := |L| + 1) (by positivity) _ a b
    (outer_core hl tn i)
  exact ⟨h.1, h.2, by exact_mod_cast rm.hi⟩

theorem coarse :
    ∃ (a : Bond) (C : ℝ), 0 < C ∧
     ∀ (I : Type) [Fintype I] [DecidableEq I] (K : ℝ),
      ∃ b : Bond, ∀ (i : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
       ∀ {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)} {s f},
        star g * g = 1 → Tracks K s g f p →
        CoarseTest a C ε K (b.fee n) i f p := by
  obtain ⟨a,ha⟩ : Decays (cloud 1) := news_decay _
  refine ⟨a, risk (|1| + 1), by unfold risk; positivity, ?_⟩
  intro I _ _ K
  obtain ⟨b,hb⟩ := blot_decay I K
  refine ⟨b, fun i ε hε => ?_⟩
  filter_upwards [outer I K 1 i] with n hn g p s f ort tr
  have h := hn (orth_l2 ort) tr
  have price : Nat.card I * cloud 1 i ≤ Nat.card I * a.fee i + ε := by
    refine le_add_of_le_of_nonneg ?_ hε.le
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ha i)) (by positivity)
  refine ⟨?_, ?_, h.correction.trans price, ?_⟩
  · refine le_trans ?_ ((le_abs_self _).trans (hb n))
    refine le_trans ?_ tr.spots
    apply OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Law.prob_mono
    intro x _ hlt spot
    rw [rss_symm] at hlt
    exact hlt.not_ge (by simpa using predict_rss (orth_l2 ort) x spot)
  · refine le_add_of_le_of_nonneg ?_ hε.le
    simpa only [ne_comm, root] using h.crossing
  · have z := h.due_new.trans price
    rw [due_eq] at z
    exact z

/-- Approximate fractional-part residual, sent given input corners.
For the activation bridge. -/
lemma powder (I : Type) [Fintype I] (K L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)},
      StateSpace.L2Bound L g → Implements K g p →
      ∃ f : box I n → I → ℝ,
        due (through 0) f ≤ (cloud L 0 + 1) * Nat.card I ∧
        ∀ x, dist (motes (p x) - g *ᵥ motes x) (f x) ≤ ε := by
  classical
  filter_upwards [outer I K L 0, (decay_tick.const_mul K).clear he,
    (decay_mist I (blot_decay I K)).clear zero_lt_one] with n hz hr hm g p hl hp
  obtain ⟨s, f, tr⟩ := hp.2.2
  let d x := motes (p x) - g *ᵥ motes x
  let a x := coarsePrediction f x - corners (p x)
  let msg x := if spot g f p K x then a x else d x
  refine ⟨msg, ?_, fun x => ?_⟩
  swap
  · rw [motes_eq (p x)]
    unfold msg
    split
    · unfold a
      rename_i h
      rw [dist_eq_norm, sub_right_comm, sub_sub_sub_cancel_right,
        ← dist_eq_norm]
      exact (predict_spot _ h).trans hr
    · rw [← motes_eq]
      exact (dist_self _).trans_le he.le
  cases isEmpty_or_nonempty I
  · refine (due_via (fun _ => ()) (fun _ _ _ _ => Subsingleton.elim ..)).trans ?_
    simp
  rw [add_mul, mul_comm (cloud _ _)]
  refine (due_patch (fun x => through 0 (p x)) _ (fun x => (x,x)) tr.spots ?_ ?_).trans ?_
  · intro x y eq eq' h h'
    have e : corners (p x) = corners (p y) := by
      funext i
      rw [corner_block, corner_block, (eq_through (k := 0) (by omega) (by omega)
        (p x) (p y) i).mpr (congrFun eq' i)]
    unfold msg
    rw [ite_eq_left (not_not.mp h), ite_eq_left (not_not.mp h')]
    unfold a
    rw [predict_read x y eq, e]
  · intro x y _ _ _ _ h
    exact congrArg _ (congrArg Prod.fst h)
  · have q := (hz hl tr).due_new
    rw [Nat.cast_zero] at q
    refine add_le_add q (hm.trans ?_)
    rw [one_mul]
    exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos (α := I)))

/-- Pool: pretranslate by a shift, then implement. -/
lemma pooled [CodeLaw] (I : Type) [Fintype I] [DecidableEq I] (K : ℝ) :
    ∃ J, ∀ {n} {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)},
      |g.det| = 1 → Implements K g p →
      ∀ v, Implements J g ((Equiv.addRight v).trans p) := by
  obtain ⟨b,h⟩ := CodeLaw.translation I
  obtain ⟨j,m⟩ := CodeLaw.trans I b K
  exact ⟨j, fun d hp v => by simpa using m (by simp) d (h _ v) hp⟩

omit [Digit] in
lemma summable_fee (a : Bond) : Summable a.fee := by
  unfold fee
  simp_rw [mul_comm (-a.rate)]
  exact (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr a.rate_pos)).mul_left _

lemma paired_swap (p : Equiv.Perm (box I n)) (k : ℤ) :
    let r := ((radial (ι := I) n).cut (fun _ => k)).split
    Paired p k (unif _) Prod.fst
      (fun (x,y) => p.symm (r.symm (y, through k (p x)))) := by
  dsimp only
  let s := (radial (ι := I) n).cut (fun _ => k)
  refine ⟨fair_fst, ?_, ?_⟩
  · have h := (((fair (p.prodCongr (Equiv.refl _))).then
      (fair (rinse s))).then fair_fst).then (fair p.symm)
    simpa [rinse, sendQ_apply, Fair, through, s] using h
  · intro ω
    rw [p.apply_symm_apply]
    simp [through]

/-- Deterministic estimates on pieces, and exception accounting.
Pair union-bound step moved from Inner rss_move. -/
lemma piece_test : PieceTest := by
  intro I _ _ K
  obtain ⟨b,hb⟩ := (blot_decay I K).major.exists
  refine ⟨b, ?_⟩
  intro n g p s f ort tr
  have see (x : box I n) : scale n x.xy = x.site := by
    rw [xy_eq, scale, ←tick_nat, inv_smul_smul₀ (tick_pos _).ne']
  have cost : MostlyGrid (b.fee n) (regular s f p K 1) :=
    (tr.regular_cost.weaken (hb n)).mono fun _ h =>
      ⟨h.1, fun z hz => h.2 z (hz.trans wide)⟩
  refine ⟨see, cost, ?_, ?_, ?_⟩
  · intro k Ω μ x x' h ok
    let bad y := ¬ ok y
    have pb : (unif _).prob bad ≤ b.fee n := cost.equiv p.symm
    refine le_trans (μ.union_bound Finset.univ
      (fun b : Bool => fun ω => bad (if b then x ω else x' ω)) ?_) ?_
    · intro ω _
      rw [not_and_or]
      exact Or.rec (fun h => ⟨true, Finset.mem_univ _, h⟩)
                   (fun h => ⟨false, Finset.mem_univ _, h⟩)
    · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← μ.prob_map x bad, ← μ.prob_map x' bad, h.uniform, h.uniform', two_mul]
      exact add_le_add pb pb
  · intro x
    refine ⟨corner_near x, fun h hx => ?_⟩
    simpa only [abs_one] using forecast_stroke (orth_l2 ort) x (tr.stroke h hx)
  · intro x y k hk same
    have near := heads_near same
    refine ⟨⟨near, (tick_strict.monotone hk).trans_eq tick_zero⟩, fun hx hy g => ?_⟩
    have self : shares s y y.xy := by rw [shares, see]; exact ⟨hy.1, fun _ _ => .rfl⟩
    rw [dist_eq_norm] at near
    simpa only [abs_one, one_mul] using rss_affine (orth_l2 ort) near
      (plus_stroke (tr.stroke hx g) (tr.stroke hy self))

end OAI.NumberTheory.Transcendence.PeriodBounds.Pool
