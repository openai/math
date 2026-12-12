module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CoordinateCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FrameNorms

/-! # Asymptotic cost of passing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable {α : Type} {U : Filter α} {k : α → ℝ}

/-- An error negligible compared to the square root of the log scale. -/
abbrev Faint (U : Filter α) (k : α → ℝ) (x : α → ℝ) : Prop :=
  Tendsto (fun i => x i / √(Real.log (k i))) U (𝓝 0)

lemma faint_const (hk : Tendsto k U atTop) (c : ℝ) : Faint U k (fun _ => c) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hk))

lemma faint_add {x y} (hx : Faint U k x) (hy : Faint U k y) :
    Faint U k (fun i => x i + y i) := by
  simpa [Faint, add_div] using hx.add hy

lemma faint_mul (c : ℝ) {x} (hx : Faint U k x) : Faint U k (fun i => c * x i) := by
  simpa [Faint, mul_div_assoc] using hx.const_mul c

lemma faint_of_bound {x y} (hy : Faint U k y)
    (h : ∀ᶠ i in U, 0 ≤ x i ∧ x i ≤ y i) : Faint U k x :=
  squeeze_zero' (h.mono fun _ hi => div_nonneg hi.1 (Real.sqrt_nonneg _))
    (h.mono fun _ hi => div_le_div_of_nonneg_right hi.2 (Real.sqrt_nonneg _)) hy

lemma faint_of_sq {x : α → ℝ}
    (hx : ∀ᶠ i in U, 0 ≤ x i)
    (h : Tendsto (fun i => x i ^ 2 / Real.log (k i)) U (𝓝 0)) :
    Faint U k x := by
  have e := h.sqrt
  rw [Real.sqrt_zero] at e
  apply e.congr'
  filter_upwards [hx] with i hi
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hi]

lemma Like.log {x : α → ℝ} (h : Like U k x) (hk : Tendsto k U atTop) :
    Tendsto (fun i => Real.log (x i) / Real.log (k i)) U (𝓝 1) := by
  obtain ⟨c,hc,h⟩ := h
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun i => Real.log c / Real.log (k i)) U (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hk)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hk.eventually (eventually_gt_atTop 1), h] with i ki h
  have kp := zero_lt_one.trans ki
  have xp : 0 < x i := pos_of_mul_pos_right (kp.trans_le h.1) hc.le
  have h₁ := Real.log_le_log kp h.1
  have h₂ := Real.log_le_log xp h.2
  rw [Real.log_mul hc.ne' xp.ne'] at h₁
  rw [Real.log_mul hc.ne' kp.ne'] at h₂
  rw [Real.dist_eq, abs_le]
  have := Real.log_pos ki
  constructor <;> field_simp <;> linarith

lemma Like.ratio {x : α → ℝ} (h : Like U k x) (hk : Tendsto k U atTop) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in U, x i / k i ≤ c := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,(h.and (hk.eventually (eventually_gt_atTop 0))).mono fun i hi =>
    (div_le_iff₀ hi.2).mpr hi.1.2⟩

variable [Digit] {A : α → Arena} {m : ∀ i, Meter (A i)}
variable {X : α → Type} {a b : ∀ i, A i (X i)} {z : ∀ i, X i → ℂ} {u : ℝ}
local notation "b₀" => Digit.val

variable {β : Type} {key : α → β}

lemma Like.key_depths {d : α → ℕ}
    (hd : Like U k (fun i => (b₀:ℝ)^d i)) :
    ∃ S : Set (ℝ → ℕ), S.Finite ∧ ∀ᶠ i in U, ∃ f ∈ S, f (k i) = d i := by
  classical
  obtain ⟨c,hc,g⟩ := hd
  have b : (1:ℝ) < b₀ := by exact_mod_cast Digit.prime.one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (c*c) b
  have e (k : ℝ) : ∃ d : ℕ, k ≤ c*(b₀:ℝ)^d := by
    obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (k/c) b
    exact ⟨d, (div_le_iff₀' hc).mp hd.le⟩
  let f z := Nat.find (e z)
  refine ⟨Set.range (fun a : Fin n => fun z => f z + a.val), Set.finite_range _, ?_⟩
  filter_upwards [g] with i gi
  have lo : f (k i) ≤ d i := Nat.find_min' _ gi.1
  have hi : d i < f (k i) + n := by
    rw [← pow_lt_pow_iff_right₀ b, pow_add, mul_comm]
    have := mul_le_mul_of_nonneg_left (Nat.find_spec (e (k i))) hc.le
    rw [← mul_assoc] at this
    exact (gi.2.trans this).trans_lt (by gcongr)
  exact ⟨_,⟨⟨d i - f (k i), by omega⟩,rfl⟩,Nat.add_sub_of_le lo⟩

lemma Pass.each (h : Pass U k key m u a z)
    {s : Set ℝ} (hs : s ∈ 𝓝 (0:ℝ))
    {Q : β → Type} [∀ i, Alphabet (Q i)] (w : ∀ i, Q i → ℂ)
    (C : ℝ) :
    ∀ᶠ i in U, EvenList (w (key i)) ∧ (∀ q, ‖w (key i) q‖ ≤ C) →
      (m i).fee u (a i) (tone (z i) (w (key i))) / √(Real.log (k i)) ∈ s := by
  classical
  let v i := if EvenList (w i) ∧ ∀ q, ‖w i q‖ ≤ C then w i else fun _ => 0
  have ev (i) : EvenList (v i) := by
    unfold v
    split
    · exact (by assumption : EvenList (w i) ∧ _).1
    · exact ⟨.refl _, by simp⟩
  have bd (i q) : ‖v i q‖ ≤ max C 0 := by
    unfold v
    split
    · rename_i H
      exact (H.2 q).trans (le_max_left ..)
    · simp
  filter_upwards [(h _ v ev ⟨_,bd⟩).eventually (p := (· ∈ s)) hs] with i hi
  intro ok
  rw [← show v (key i) = w (key i) from ite_eq_left ok]
  exact hi

lemma Pass.whistle {d : α → ℕ} (h : Pass U k k m u a z)
    (hk : Tendsto k U atTop) (hd : Like U k (fun i => (b₀:ℝ)^d i)) :
    Faint U k (fun i => (m i).fee u (a i) (tone (z i) (whistle (k i) (b₀ ^ d i)))) := by
  obtain ⟨C,-,hc⟩ := hd.ratio hk
  obtain ⟨S,hS,g⟩ := hd.key_depths
  have := hS.fintype
  apply tendsto_def.mpr
  intro s hs
  have H := eventually_all.mpr (fun f : S =>
    h.each hs (fun x => CuspComparison.whistle x (b₀ ^ f.val x)) (16*C))
  filter_upwards [hc, hk.eventually (eventually_gt_atTop 0), H, g] with i hi hk G gi
  obtain ⟨f,hf,e⟩ := gi
  specialize G ⟨f,hf⟩
  change (m i).fee u (a i) (tone (z i) (CuspComparison.whistle (k i) (b₀ ^ d i))) /
    √(Real.log (k i)) ∈ s
  rw [← e]
  rw [← e] at hi
  apply G
  refine ⟨even_wave .., fun q => (norm_whistle hk _).trans ?_⟩
  rw [Nat.cast_pow]
  gcongr

lemma bill_vanish (hk : Tendsto k U atTop)
    {d : α → ℕ} (hd : Like U k (fun i => (b₀:ℝ)^d i))
    {κ : Type} [Fintype κ] (D : ℝ)
    {z : ∀ i, κ → X i → ℂ} (p : ∀ j, Pass U k k m u a (fun i => z i j)) :
    Tendsto (fun i => (m i).bill (k i) (d i) D u (a i) (z i) / Real.log (k i))
      U (𝓝 0) := by
  obtain ⟨C,-,hc⟩ := hd.ratio hk
  have r : Faint U k (fun i => (b₀:ℝ)^d i / k i) := by
    apply faint_of_bound (faint_const hk C)
    filter_upwards [hc, hk.eventually (eventually_gt_atTop 0)] with i hi hk
    exact ⟨by positivity, hi⟩
  simp only [Meter.bill, Finset.sum_div]
  rw [show (0:ℝ) = ∑ _j : κ, (0:ℝ) by simp]
  refine tendsto_finsetSum _ fun j _ => ?_
  have hm := faint_mul 2 (faint_add ((p j).whistle hk hd)
    (faint_mul 4 (faint_mul (D+1) (faint_mul 16 r))))
  have lim := (hd.log hk).sqrt.mul hm
  rw [mul_zero] at lim
  apply lim.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 1)] with i hi
  have := Real.log_pos hi
  rw [Real.sqrt_div' _ this.le, div_mul_div_comm, Real.mul_self_sqrt this.le]

variable [∀ i, Fold (A i)]

structure Season (U : Filter α) (k : α → ℝ) (m : ∀ i, Meter (A i)) : Prop where
  grows : Tendsto k U atTop
  laws : ∀ᶠ i in U, ∃ toll, (m i).Laws (k i) toll

lemma robust (s : ∀ᶠ i in U, ∃ toll, (m i).Laws (k i) toll) : Robust U k m := by
  intro β key u X a b z d p Q _ w hw bd
  apply faint_of_bound (faint_add (p _ w hw bd) (faint_mul 2 d))
  filter_upwards [s] with i hi
  obtain ⟨_,h⟩ := hi
  exact ⟨h.nonneg .., by rw [dist_comm]; exact h.lip ..⟩

lemma Pass.move (p : Pass U k key m u a z) (s : Season U k m)
    (d : Faint U k (fun i => dist (a i) (b i))) :
    Pass U k key m u b z :=
  robust s.laws key u d p

lemma Pass.chord {v} (p : Pass U k key m u a z) (q : Pass U k key m v b z)
    (s : Season U k m) (t : I) :
    Pass U k key m ((1 - (t:ℝ))*u + t*v) (fun i => chord (a i) (b i) t) z := by
  intro Q _ w hw bd
  apply faint_of_bound (faint_add (faint_mul (1 - (t:ℝ)) (p _ w hw bd))
    (faint_mul t (q _ w hw bd)))
  filter_upwards [s.laws] with i hi
  obtain ⟨_,h⟩ := hi
  exact ⟨h.nonneg .., h.chord_le ..⟩

variable [Arena.Facts] [DigitBand.CropLaw] [∀ i, FlagInterpolation (A i)]

theorem cost (hw : ∀ᶠ i in U, ∃ toll, (m i).Laws (k i) toll) : Cost U k m := by
  intro hk t κ _ ι _ B lead d C z hc cmp blocks R ok sq goal
  let D := 1 + C
  have hd : 0 ≤ D := by unfold D; positivity
  have query := blocks.mono (fun i hi => hi.direct hc)
  let := Fintype.ofFinite κ
  have s : Season U k m := ⟨hk, hw⟩
  let p : R := fun i => (B i).step (A i) t 0
  have kp := hk.eventually (eventually_gt_atTop 1)
  have low (a : R) (ha : ok a) : Floor U goal (sq a) := by
    have e := ((cmp.log hk).const_mul goal).sub
      ((bill_vanish hk cmp D ha.2).const_mul (2*t.width))
    rw [mul_one, mul_zero, sub_zero] at e
    refine ⟨_,e,?_⟩
    filter_upwards [kp, query, ha.1, hw] with i hi g lo l
    obtain ⟨_,l⟩ := l
    rw [← mul_div_assoc, ← mul_div_assoc (2*t.width), ← sub_div]
    exact div_le_div_of_nonneg_right (l.score (zero_lt_one.trans hi) t hd g lo)
      (Real.log_pos hi).le
  intro a ha
  refine ⟨low a ha, ?_, ?_, ?_⟩
  · intro b hb sa sb
    let mid : I := ⟨1/2, by constructor <;> norm_num⟩
    let c : R := fun i => chord (a i) (b i) mid
    have ck : ok c := by
      constructor
      · filter_upwards [ha.1, hb.1] with i hi gi using Lower.chord hi gi mid
      · intro j
        have f := (ha.2 j).chord (hb.2 j) s mid
        rw [show (1 - (mid:ℝ))*t.u + mid*t.u = t.u by ring] at f
        exact f
    obtain ⟨g,hg,le⟩ := low c ck
    apply faint_of_sq (Eventually.of_forall fun _ => dist_nonneg)
    have e := (((sa.sub hg).add (sb.sub hg)).const_mul 2)
    rw [sub_self, add_zero, mul_zero] at e
    refine squeeze_zero' ?_ ?_ e
    · filter_upwards [kp] with i hi using div_nonneg (sq_nonneg _) (Real.log_pos hi).le
    · filter_upwards [kp, le] with i hi gi
      have cat := div_le_div_of_nonneg_right (cn (a i) (b i) mid (p i)) (Real.log_pos hi).le
      rw [dist_comm (p i), dist_comm (p i), dist_comm (p i),
        show (mid:ℝ) = 1/2 from rfl] at cat
      unfold sq c at gi
      unfold sq
      unfold p at cat
      linear_combination 4 * cat + 4 * gi
  · intro up
    have e := (bill_vanish hk cmp D ha.2).neg
    rw [neg_zero] at e
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds
    · filter_upwards [kp, query, ha.1, hw] with i hi g lo l
      obtain ⟨_,l⟩ := l
      have lens := l.hot_length (zero_lt_one.trans hi) t hd g lo
      rw [width_slot] at lens
      rw [← neg_div]
      refine div_le_div_of_nonneg_right ?_ (Real.log_pos hi).le
      linear_combination lens
    · filter_upwards [kp, query, ha.1, up] with i hi g lo ui
      refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (Real.log_pos hi).le
      rw [mul_assoc, ← width_slot (B i) (lead i)]
      exact len_slot_le g.room (t := t) ⟨t.le,lo,ui⟩
  · refine ⟨_, bill_vanish hk cmp D ha.2, ?_⟩
    filter_upwards [kp, query, ha.1, hw] with i hi g lo l
    obtain ⟨_,l⟩ := l
    rw [← width_slot (B i) (lead i)]
    exact fun s => ⟨cold_entropy g.room t s, l.hot_entropy (zero_lt_one.trans hi) t hd g lo s⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
