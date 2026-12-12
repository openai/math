module

public import OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Register.GradeLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Strip
public import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSteps
public import OAI.NumberTheory.Transcendence.Schanuel.Register.BasisChange

/-!
# Weight strips retain gap

Lengths at the marker step determined by bit counts.
On a resolved interval, low-bit cuts retain length differences once wide enough.
Then weight strips too, since only differ by dropping cold low bits.

Also: digit-square results dressed for weight cuts, and commuting
push-square on exact intervals.

Assembly proof of `WeightCut.Contract`.
-/

public noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.WeightCut

open Growth Growth.LimitState Register FullRegister Filter
open scoped Alphabet

section

variable {ι α : Type} {R : ℕ} {M : DigitScale ι}
variable [StateSpace.Facts] [DigitScale.Facts]

lemma marker_uniform (M : DigitScale ι) (α : Type) [Finite α] {w : ℕ} (hw : w ≤ R) :
    wcut M R (fun _ => w) (marker M α) =
      step M.toScaledFamily (outer M R) α (mid M (R-w)) := by
  let a : ι → ℕ := fun i => start R w (M.k i) (M.N i)
  change strip (fun _ => a) _ (step _ _ _ _) = _
  rw [strip_const_step M M.width _ _ a _ ((outer_le ..).mono fun _ h => end_le hw h)]
  apply step_congr
  filter_upwards [outer_le M R] with i hi
  simp only [outer, band] at hi
  simp only [Pi.sub_apply, a, start, mid]
  have e := radius_add (R-w) w (M.k i)
  rw [Nat.sub_add_cancel hw] at e
  omega

lemma marker_weight_zero (M : DigitScale ι) (R : ℕ) (α : Type) [Finite α] :
    wcut M R 0 (marker M α) = step M.toScaledFamily _ α (mid M R) :=
  marker_uniform M α (Nat.zero_le R)

lemma length_marker_uniform (M : DigitScale ι) (α : Type) [Finite α] {w : ℕ} (hw : w ≤ R) :
    (wcut M R (fun _ => w) (marker M α)).length =
      Nat.card α * (2 * ((R+w : ℕ) : RealGerm M.U)) := by
  rw [marker_uniform M α hw, length_step, ← mass_mid]
  have e (i : ι) : outer M R i - mid M (R-w) i = mid M (R+w) i := by
    have h := radius_add (R-w) w (M.k i)
    rw [Nat.sub_add_cancel hw] at h
    rw [outer, band, mid, mid, radius_add]
    omega
  simp_rw [e]

section

variable [Finite α]

lemma strip_intervalContraction (M : DigitScale ι) (n : ι → ℕ) (s : α → ι → ℕ) (b : ι → ℕ) :
    IntervalContraction (strip s b : Register M.toScaledFamily n α → _) :=
  intervalContraction_forward (M.quasi_slice ..) 1

private lemma from_bits {x y : FullRegister M α}
    (hx : Band 0 1 x) (hy : Band 0 1 y) (h : x ≤ y)
    (d : ι → ℕ) (hd : d ≤ M.width)
    (he : (lowBits d y).D (lowBits d x) = y.D x)
    (b : ι → ℕ) (hb : ∀ᶠ i in M.U, d i ≤ b i) :
    (strip 0 b y).length - (strip 0 b x).length = y.length - x.length := by
  refine (((strip_intervalContraction M b 0 d).length_eq_comp_iff (strip_intervalContraction M _ 0 b) h).mp ?_).1
  have hf : ∀ᶠ i in M.U, ∀ _ : α, 0 + d i ≤ b i := hb.mono (fun _ h' _ => by simpa using h')
  rw [strip_strip 0 b y 0 d hf, strip_strip 0 b x 0 d hf, add_zero]
  rw [← D_of_le h, ← D_of_le (strip_mono 0 d h), ← he]
  rw [← strip_zero hd hx.upper, ← strip_zero hd hy.upper]
  rfl

lemma uniform_exact {lo : FullRegister M α}
    (hl : Band 0 1 lo) (hle : lo ≤ marker M α) (hr : Signs.Resolved lo (marker M α)) :
    ∀ᶠ R in atTop, ∀ w ≤ R,
      (wcut M R (fun _ => w) (marker M α)).length - (wcut M R (fun _ => w) lo).length =
        (marker M α).length - lo.length := by
  obtain ⟨c, hc⟩ := hr
  filter_upwards [radius_lower c] with R hR w hw
  let s := offset M R (fun _ : α => w)
  let b := M.N + mid M (R+w)
  have hb : ∀ᶠ i in M.U, Signs.cut M c i ≤ b i :=
    (M.K.grows.eventually hR).mono fun _ hi => (min_le_right ..).trans
      (Nat.add_le_add_left (hi.trans (radius_mono (Nat.le_add_right ..) _)) _)
  have hf : ∀ᶠ i in M.U, ∀ a, s a i + outer M R i ≤ b i :=
    (outer_le M R).mono fun _ hi _ => (start_end hi).le
  have hwide : ∀ᶠ i in M.U, 0 + b i ≤ M.width i := by
    filter_upwards [outer_le M R] with i hi
    rw [zero_add]
    exact (start_end hi).ge.trans (end_le hw hi)
  have nest (x : FullRegister M α) :
      strip s (outer M R) (strip 0 b x) = wcut M R (fun _ => w) x := by
    rw [strip_strip 0 b x s _ hf, zero_add]
  rw [← from_bits hl (band_marker ..) hle _ (fun i => min_le_left ..) hc b hb, ← nest, ← nest]
  refine (strip_intervalContraction M b s _).length_sub ?_
    ⟨(band_strip _ _ (band_marker ..)).lower, le_rfl⟩
    ⟨(band_strip _ _ hl).lower, strip_mono _ _ hle⟩
  rw [nest, strip_anchor zero_le_one hf, length_anchor, length_anchor, map_zero, zero_mul,
    zero_mul, length_marker_uniform M α hw, ← mass_mid]
  have hstep : strip 0 b (marker M α) = step _ _ α (M.N-0) :=
    strip_const_step M _ α _ 0 b hwide
  rw [hstep, tsub_zero, length_step]
  simp [b]

end

lemma wcut_lineup [Finite α] (R : ℕ) (w : α → ℕ) (x : α → FullRegister M Unit) :
    wcut M R w (lineup x) =
      lineup (fun i => wcut M R (fun _ => w i) (x i)) :=
  strip_lineup ..

lemma length_cut_marker (M : DigitScale ι) (R : ℕ)
    {α : Type} [Fintype α] {w : α → ℕ} (hw : ∀ i, w i ≤ R) :
    (wcut M R w (marker M α)).length = 2 * ∑ i, (R + (w i : RealGerm M.U)) := by
  rw [← lineup_marker, wcut_lineup, length_lineup, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [length_marker_uniform M _ (hw i), Nat.card_unique, Nat.cast_one, one_mul, Nat.cast_add]

lemma resolved_exact {lo : FullRegister M Unit}
    (hl : Band 0 1 lo) (hle : lo ≤ marker M Unit)
    (hr : Signs.Resolved lo (marker M Unit)) :
    ∀ᶠ R in atTop, Exact M R lo := by
  filter_upwards [uniform_exact hl hle hr] with R h α _ w hw
  let := Fintype.ofFinite α
  rw [← lineup_marker (J := α), wcut_lineup, wcut_lineup]
  simp only [length_lineup, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => h _ (hw i)

/-! ## Squares -/

open MovingFlags Specialization

variable [Fintype α] [DecidableEq α] {w : α → ℕ}
variable {β : Type} [Fintype β] [DecidableEq β] {v : β → ℕ}

omit [StateSpace.Facts] [DigitScale.Facts] in
lemma turn_entry_eq (R : ℕ) (w : α → ℕ) (v : β → ℕ) (g : Matrix β α (UltraGerm M.U ℂ)) (j i) :
    M.dy (offset M R v j) * (dial M.K).turn w v g j i =
      M.dy (offset M R w i) * g j i := by
  rw [turn_entry R _ M.N]
  change _ * (_ * (M.dy (offset M R w i) / M.dy (offset M R v j))) = _
  rw [mul_left_comm, mul_div_cancel₀ _ (M.dy_ne_zero _), mul_comm]

variable {m : Matrix β α (UltraGerm M.U ℤ)}

/-- Arrow descent for weight cuts. -/
lemma descends (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
    {x : FullRegister M α} {y : FullRegister M β} (hy : Band 0 1 y) (hy' : y ≤ marker M β)
    (h : Arrow ((dial M.K).turn w v (m.map (glow M.U))) x y) :
    Arrow (m.map (glow M.U)) (wcut M R w x) (wcut M R v y) :=
  h.slice (fits M R hw) (turn_entry_eq R w v _) (offset_le M R hv) hy.lower hy'

lemma pull_sq (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
    (hm : M.Small m) (y : FullRegister M β) :
    pull (m.map (glow M.U)) (wcut M R v y) =
      wcut M R w (pull ((dial M.K).turn w v (m.map (glow M.U))) y) :=
  pull_slice (fits M R hw) (fits M R hv) (turn_entry_eq R w v _) hm y

lemma push_sq_le (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
    (hm : M.Small m) {x : FullRegister M α} (hx : Band 0 1 x) :
    push (m.map (glow M.U)) (wcut M R w x) ≤
      wcut M R v (push ((dial M.K).turn w v (m.map (glow M.U))) x) :=
  push_strip_le (pull_sq hw hv hm) hx

omit [StateSpace.Facts] [DigitScale.Facts] in
lemma smallGL_integer (α : Type) [Fintype α] [DecidableEq α]
    {c : UltraGerm M.U ℤ} (hc : M.K.log.Sub c) (hc' : c ≠ 0) :
    M.SmallGL (glow M.U c • (1 : Matrix α α (UltraGerm M.U ℂ))) ((glow M.U c)⁻¹ • 1) := by
  have h : glow M.U c ≠ 0 := by simpa using (glow_injective M.U).ne hc'
  refine ⟨⟨?_, ?_⟩, hc.glow.smul_one, LogScale.Good.smul_one ?_⟩
  · simp [smul_smul, h]
  · simp [smul_smul, h]
  clear hc hc' h
  induction c using Germ.inductionOn with
  | _ c =>
    refine M.K.log.sub_of_bounded (x := fun i => (c i : ℂ)⁻¹) 1 (.of_forall fun i => ?_)
    by_cases hi : c i = 0
    · simp [hi]
    rw [norm_inv, Complex.norm_intCast]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Int.one_le_abs hi

private lemma base_push_sq (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
    (hm : M.Small m)
    {n : Matrix α β (UltraGerm M.U ℤ)} (hn : M.Small n)
    {x : FullRegister M α} {y : FullRegister M β}
    (hx : Band 0 1 x) (hy : Band 0 1 y)
    (a : Arrow ((dial M.K).turn w v (m.map (glow M.U))) x y)
    (a' : Arrow ((dial M.K).turn v w (n.map (glow M.U))) y x)
    (len :
      (push ((m*n).map (glow M.U)) (wcut M R v y)).length = (wcut M R v y).length) :
    push (m.map (glow M.U)) (wcut M R w x) =
      wcut M R v (push ((dial M.K).turn w v (m.map (glow M.U))) x) := by
  have h : push (n.map (glow M.U)) (wcut M R v y) ≤ wcut M R w x :=
    (push_sq_le hv hw hn hy).trans (strip_mono _ _ (a'.push_le hx.lower))
  rw [Matrix.map_mul, push_mul hm.glow hn.glow] at len
  refine eq_of_length_le (push_sq_le hw hv hm hx) ?_
  exact (length_mono (strip_mono _ _ (a.push_le hy.lower))).trans
    (len.ge.trans (length_mono (push_mono _ h)))

private lemma turn_arrow
    (hm : M.Small m) (hwt : PreservesWeights w v m) {lo : FullRegister M Unit} (hl : Maxwell M lo) :
    Arrow ((dial M.K).turn w v (m.map (glow M.U)))
      (lineup (fun _ => lo)) (lineup (fun _ => lo)) := by
  have hg : M.Small ((dial M.K).turn w v (m.map (glow M.U))) :=
    (dial M.K).turn_sub _ _ hm.glow (fun {_ _} hij => by rw [Matrix.map_apply, hwt hij, map_zero])
  exact arrow_lineup_lineup.mpr fun i j => hl _ (hg i j)

lemma push_sq (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
    (hm : M.Small m) (hwt : PreservesWeights w v m)
    (hsec : ∃ c : UltraGerm M.U ℤ, M.K.log.Sub c ∧ c ≠ 0 ∧
      ∃ n : Matrix α β (UltraGerm M.U ℤ), m * n = c • 1 ∧ M.Small n ∧ PreservesWeights v w n)
    {lo : FullRegister M Unit} (hl : Band 0 1 lo) (hmx : Maxwell M lo)
    (he : Exact M R lo)
    {x : FullRegister M α} (hx : x ∈ Set.Icc (lineup (fun _ => lo)) (marker M α)) :
    push (m.map (glow M.U)) (wcut M R w x) =
      wcut M R v (push ((dial M.K).turn w v (m.map (glow M.U))) x) := by
  obtain ⟨c,hc,hc',n,sec,hn,hwt'⟩ := hsec
  have h₀ (J : Type) [Finite J] : Band 0 1 (lineup (fun _ : J => lo)) :=
    band_lineup.mpr ⟨zero_le_one, fun _ => hl⟩
  refine push_strip_range (pull_sq hw hv hm) (h₀ _).lower (band_marker ..).upper
    (he _ _ hw) ?_ hx
  refine base_push_sq hw hv hm hn (h₀ α) (h₀ β)
    (turn_arrow hm hwt hmx) (turn_arrow hn hwt' hmx) ?_
  rw [sec, Matrix.map_smulₛₗ _ (glow M.U) _ (fun _ => map_mul ..),
    ← RingHom.mapMatrix_apply, map_one]
  exact length_push (smallGL_integer β hc hc') (band_strip _ _ (h₀ β)).lower

end

theorem Contract.of_estimates [DigitScale.Facts] : Contract where
  wcut_marker := marker_weight_zero
  length_wcut_marker := length_cut_marker
  exact_eventually := resolved_exact
  arrow_wcut hw hv _ _ _ hy _ hy' _ _ h := descends hw hv hy hy' h
  pull_wcut hw hv _ hm _ _ := pull_sq hw hv hm _
  push_wcut hw hv _ hm := push_sq hw hv hm

end OAI.NumberTheory.Transcendence.Schanuel.WeightCut
