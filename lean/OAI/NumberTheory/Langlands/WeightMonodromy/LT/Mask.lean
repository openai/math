module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Gain
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tick
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Separation
import OAI.ArithmeticGeometry.Langlands.Packing

/-!
# A finite mask (pole and powered-row arguments)

Assuming no collision at a chosen coordinate, construct a finite-valued
dial on an array of words. Each dial is inexpensive along tile increments
if the corresponding coefficient is cheap. The late dial even works with
a large numerator budget.

The late dial minus the sum of early dials -- the `ripple` -- descends to
prefixes, and shifts predictably under one chosen coordinate increment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open NumberField Module Set Real

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n b : ℕ} {ι : Type} [Fintype ι]

/-- The early readings and their linear combination. -/
def pick (z W : ι → Word K n) : Option ι → Word K n
  | some i => W i
  | none => ∑ i, z i * W i

/-- Late budget may differ from early. -/
def budget (L D : ℝ) : Option ι → ℝ
  | some _ => L
  | none => D

/-- A family of finite-group dials. -/
structure Mask (c : Codec E K) (hb : b ≤ n) (z : ι → Word K n)
    (j : ι) (H : Type) [AddCommGroup H] (R : Word K b → H → Prop) (L D toll : ℝ) where
  dial : Option ι → (ι → Word K n) → H
  ripple : (ι → Word K b) → H
  late (W) : dial none W = (∑ i, dial (some i) W) + ripple (Word.reduce hb ∘ W)
  shift {r t} (hr : R r t) (V V') (he : ∀ i, i ≠ j → V' i = V i) (hj : V' j = V j + r) :
    ripple V' = ripple V + t
  cost (a) {w} (hw : CheapWord c w L (budget L D a))
      {X : Type} [Nonempty X] (W W' : X → ι → Word K n)
      (h : ∀ x, ∃ d ∈ (Tile.word c hb).patch,
        pick z (W' x) a = pick z (W x) a + w * d) :
    logSize (range fun x => dial a (W' x) - dial a (W x)) ≤ toll

variable (K) in
abbrev Letters (d : ℕ) := Fin (absDegree K) → ZMod ((resChar K).val ^ d)

instance (d : ℕ) : Finite (Letters K d) := by
  have : NeZero ((resChar K).val ^ d) := ⟨pow_ne_zero _ (resChar K).prop.ne_zero⟩
  unfold Letters
  infer_instance

/-- Existence statement with uniform constant. The depth n
needs to absorb D and a constant multiple of b, in log-base units. -/
def MaskRule (c : Codec E K) (ι : Type) [Fintype ι] (C : ℝ) : Prop :=
  ∀ (b k n : ℕ) (hb : b ≤ n) (_hk : k < b)
    (z : ι → Word K n) (j : ι) (L D : ℝ),
    0 ≤ L → 0 ≤ D → D + C*b < n * log c.base →
    ¬ Collision c (z j) (C*b) (D+C*b) →
    ∃ R, (∀ t, ∃ x, R ((resChar K).val ^ k * x) t) ∧
      Nonempty (Mask c hb z j (Letters K (b-k)) R L D (absDegree K * (C * (1+L))))

private theorem mask_pi
    {c : Codec E K} {hb : b ≤ n} {z : ι → Word K n} {j : ι}
    {H : Type} [AddCommGroup H] [Finite H] {L D toll : ℝ} {m : ℕ}
    {R : Fin m → Word K b → H → Prop}
    (h : ∀ i, Nonempty (Mask c hb z j H (R i) L D toll)) :
    Nonempty (Mask c hb z j (Fin m → H) (fun r t => ∀ i, R i r (t i)) L D (m * toll)) := by
  let M i := Classical.choice (h i)
  refine ⟨⟨fun a W i => (M i).dial a W, fun W i => (M i).ripple W, ?_, ?_, ?_⟩⟩
  · intro W
    funext i
    rw [Pi.add_apply, Finset.sum_apply]
    exact (M i).late W
  · exact fun hr V V' he hj => funext fun i => (M i).shift (hr i) V V' he hj
  intro a w hw X _ W W' g
  let s i := range (fun x => (M i).dial a (W' x) - (M i).dial a (W x))
  refine le_trans (b := logSize (univ.pi s)) (logSize_mono ?_) ?_
  · rintro _ ⟨x, rfl⟩ i _
    exact ⟨x, rfl⟩
  rw [logSize_pi s (fun _ => range_nonempty _)]
  exact (Finset.sum_le_sum (fun i _ => (M i).cost a hw W W' g)).trans (by simp)

private theorem mask_aux
    {c : Codec E K} (hb : b ≤ n) (z : ι → Word K n)
    (j : ι) (p : ℕ) [NeZero p] (L D toll : ℝ)
    (hL : 0 ≤ L)
    (χ : Word K n →+ UnitAddCircle) (Q : Word K b →+ UnitAddCircle)
    (hq : ∀ v, p * ‖χ (z j * c.shift n v) - Q v‖ ≤ 1)
    (hd : ∀ e : 𝓞 E, house (e : E) ≤ exp D * (2*c.C*c.base^b) →
      p * ‖χ (c.red n e)‖ ≤ 1)
    (early : finrank ℚ E * (log (8*c.C+1) + L) + log 4 ≤ toll)
    (late : 2*L + log (2*(Fintype.card ι + 3) + 3) ≤ toll) :
    Nonempty (Mask c hb z j (ZMod p) (fun r t => Q r = t.toAddCircle) L D toll) := by
  classical
  let lo (i : ι) (v : Word K b) := χ (z i * c.shift n v)
  let hi (i : ι) (x : Word K n) := χ (z i * c.high hb x)
  let fix (V : ι → Word K b) := ∑ i ∈ Finset.univ.erase j, lo i (V i)
  let ideal V := Q (V j) + fix V
  let rip V := tick p (ideal V)
  let dial : Option ι → (ι → Word K n) → ZMod p
    | some i, W => tick p (hi i (W i))
    | none, W => (∑ i, tick p (hi i (W i))) + rip (Word.reduce hb ∘ W)
  have approx W : Near p (χ (pick z W none)) (dial none W)
      (Fintype.card ι * (1/2) + (1 + 1/2)) := by
    let V := Word.reduce hb ∘ W
    have k : Near p (∑ i, lo i (V i)) (rip V) (1 + 1/2) := by
      have hj : Near p (lo j (V j) - Q (V j)) 0 1 := by
        simpa [Near] using hq (V j)
      have hs := hj.add (near_tick p (ideal V))
      have ee : lo j (V j) - Q (V j) + ideal V = ∑ i, lo i (V i) := by
        unfold ideal
        rw [← add_assoc, sub_add_cancel]
        exact Finset.add_sum_erase _ (fun i => lo i (V i)) (Finset.mem_univ j)
      rw [zero_add, ee] at hs
      exact hs
    have eq : χ (pick z W none) = (∑ i, hi i (W i)) + ∑ i, lo i (V i) := by
      rw [pick, map_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold hi lo
      rw [← map_add, ← mul_add]
      change _ = χ (z i * (c.high hb (W i) + c.low hb (W i)))
      rw [Codec.high, sub_add_cancel]
    rw [eq]
    exact (Near.sum (s := Finset.univ) (fun i _ => near_tick p (hi i (W i)))).add k
  refine ⟨⟨dial, rip, fun _ => rfl, ?_, ?_⟩⟩
  · intro r t hr V V' he hj
    have fe : fix V' = fix V := Finset.sum_congr rfl
      (fun i hi => by rw [he i (Finset.mem_erase.mp hi).1])
    unfold rip ideal
    rw [fe, hj, map_add, hr, add_right_comm, tick_add]
  intro a w hw X _ W W' h
  cases a with
  | some i =>
    obtain ⟨S, hs, hh⟩ := CheapWord.high (z := w) (c := c) hb hb hL
      (by simpa [budget] using hw)
    let g x := χ (z i * x)
    refine (logSize_near_few ((toFinite S).image g)
      (f := fun x => hi i (W' x i) - hi i (W x i)) ?_
      (fun x => (near_tick p _).sub (near_tick p _))
      (by norm_num)).trans ?_
    · intro x
      obtain ⟨d, hd', he⟩ := h x
      simp only [pick] at he
      rw [he]
      refine ⟨_, hh d hd' (W x i), ?_⟩
      unfold g hi
      rw [mul_sub, map_sub]
    · norm_num
      exact (add_le_add_left ((logSize_image_le ..).trans hs) _).trans early
  | none =>
    obtain ⟨t, ht, m, e, mp, mc, ec, te⟩ := hw
    change house (e : E) ≤ exp D at ec
    refine (logSize_near_multiple
      (C := Fintype.card ι + 3)
      (fun x => ((approx (W' x)).sub (approx (W x))).mono (by ring_nf; exact le_rfl))
      mp ?_ (by positivity)).trans ?_
    · intro x
      obtain ⟨d, hd', he⟩ := h x
      obtain ⟨a, rfl, ha⟩ := patch_lift hd'
      have hw : m * w = c.red n e := by
        apply ((show Word.Red (m : K) (m : Word K n) by
          simpa using global_red c n m).mul ht).unique
        rw [te]
        exact global_red _ _ _
      rw [he, map_add, add_sub_cancel_left, ← map_nsmul, nsmul_eq_mul, ← mul_assoc,
        hw, ← map_mul]
      exact hd _ ((house_mul_le ..).trans
        (mul_le_mul ec ha (house_nonneg _) (by positivity)))
    · refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _) late
      exact (log_le_log (by positivity) mc).trans (log_exp _).le

private lemma upper (a b c d e : ℝ) :
    ∃ M, a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M ∧ e ≤ M :=
  ⟨max a (max b (max c (max d e))), by simp⟩

theorem exists_maskRule (c : Codec E K) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 1 ≤ C ∧ MaskRule c ι C := by
  obtain ⟨A, hA, ha⟩ := separate c
  let ℓ := (resChar K).val
  have hl := (resChar K).prop
  have hl₁ : (1 : ℝ) ≤ ℓ := by exact_mod_cast hl.one_lt.le
  have := c.base_pos
  have := c.C_pos
  obtain ⟨C, c2, ce, cer, cl, cb⟩ := upper 2
    (finrank ℚ E * log (8*c.C+1) + log 4) (finrank ℚ E)
    (log (2*(Fintype.card ι + 3) + 3))
    (log A + log ℓ + log (2*c.C+1) + log c.base)
  refine ⟨C, by linarith, ?_⟩
  intro b k n hb hk z j L D hL hD hn hnc
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  let p := ℓ ^ (b-k)
  have : NeZero p := ⟨pow_ne_zero _ hl.ne_zero⟩
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  obtain ⟨q, hq⟩ := mask_target (K := K) hk p rfl
  refine ⟨fun r t => ∀ i, q i r = (t i).toAddCircle, hq,
    mask_pi (R := fun i r t => q i r = ZMod.toAddCircle (t : ZMod p)) ?_⟩
  intro i
  let Q := q i
  let R := (2*c.C+1) * c.base ^ b
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ c.one_lt_base.le)
  have hS := one_le_mul_of_one_le_of_one_le (one_le_exp hD) hR
  have rb : A * (p * R) ≤ exp (C*b) := by
    have lp : log p ≤ b * log ℓ := by
      rw [←log_pow]
      apply log_le_log (by positivity)
      unfold p
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ hl₁ (Nat.sub_le ..)
    rw [← log_le_log_iff (by positivity) (by positivity), log_exp,
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cb (by positivity))
    unfold R
    rw [log_mul (by positivity) (by positivity), log_pow]
    linarith [le_mul_of_one_le_right (log_nonneg hA) b1,
      le_mul_of_one_le_right (log_nonneg (show 1 ≤ 2*c.C+1 by linarith)) b1]
  have sb : A * (p * (exp D * R)) ≤ exp (D+C*b) := by
    rw [exp_add]
    exact le_trans (by ring_nf; exact le_rfl)
      (mul_le_mul_of_nonneg_left rb (exp_pos D).le)
  have sc : exp (D+C*b) < c.base ^ n := by
    rwa [← log_lt_log_iff (by positivity) (by positivity), log_exp, log_pow]
  obtain ⟨χ, hχ⟩ := ha n (z j) _ _ _ _ _ hR hS p1 rb sb sc hnc
    (Q.comp (c.red b).toAddMonoidHom)
  have hz : house (0 : E) = 0 := by simpa using house_intCast (K := E) 0
  refine mask_aux hb z j p L D _ hL χ Q ?_ ?_ ?_ ?_
  · intro v
    have h := hχ (c.τ v) 0 ((c.house_τ v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
      (by simpa [hz] using ((by norm_num : (0 : ℝ) ≤ 1).trans hS))
    rw [map_zero, add_zero] at h
    change ‖χ (z j * c.shift n v) - Q (c.red b (c.τ v))‖ ≤ _ at h
    rwa [c.red_τ, le_div_iff₀' (by positivity)] at h
  · intro e he
    have h := hχ 0 e (by simpa [hz] using ((by norm_num : (0 : ℝ) ≤ 1).trans hR))
      (he.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)))
    rwa [map_zero, map_zero, mul_zero, zero_add, sub_zero, le_div_iff₀' (by positivity)] at h
  · linarith [mul_le_mul_of_nonneg_right cer hL]
  · linarith [mul_le_mul_of_nonneg_right c2 hL]

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
