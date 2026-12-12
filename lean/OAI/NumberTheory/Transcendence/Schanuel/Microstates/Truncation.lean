module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.ShearBound

/-!
# Recapping and tight tests

Given a state with lower cap, capUpper by gradeQuotient with a fresh hot summand.
If the input has a cold low block, the low shear test is bounded in terms
of entropy of escaping carry; similarly for hot high block and high test.
No upper-cap assumption on the input is needed. `Ready` then follows
by applying to inputs grow(capped state).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT

namespace Microstates

variable (d : Microstates)
variable {X : Type} [Alphabet X] [AddCommGroup X]

def capUpper (x : d.A X) : d.A X :=
  gradeQuotient (mixQuot id) (x ⊠ d.hot X)

variable [StateSpace.Facts]

theorem capped_capUpper {x : d.A X} (hx : Lower d.lo x) :
    d.Capped (d.capUpper x) :=
  ⟨d.ok, Lower.gradeQuotient (hx.pack (d.caps_hot _).lower) _,
    upper_gradeQuotient_mix _ _ (d.caps_hot _).upper⟩

theorem dist_capUpper {x : d.A X} (hx : Lower d.lo x) :
    dist (d.capUpper x) x ≤ displacement id (d.hot X) x :=
  dist_gradeQuotient_mix hx _

theorem defect_capUpper_out {Y : Type} [AddCommGroup Y]
    (f : X → Y) (x : d.A X) (y : d.A Y) :
    defect f (d.capUpper x) y ≤ defect (fun p => f (p.1 + p.2)) (x ⊠ d.hot X) y :=
  defect_gradeQuotient_out ..

theorem defect_capUpper_in {Y : Type} (f : Y → X) (y : d.A Y) (x : d.A X) :
    defect f y (d.capUpper x) ≤
    defect (fun p => f p.1 - p.2) (y ⊠ x) (d.hot X) -
    defect (fun p => -p.2) (y ⊠ x) (d.hot X) := by
  have hg := entropy_gradeQuotient (zipChart (allQ Y) (mixQuot id))
    (y ⊠ (x ⊠ d.hot X)) (fun p => p.2 - f p.1)
  rewrite [gradeQuotient_zip, gradeQuotient_allQ] at hg
  have hc := entropy_pack_right y (x ⊠ d.hot X) (fun p => p.1 + p.2)
  unfold defect capUpper
  rewrite [gradeQuotient_length, add_sub_add_right_eq_sub]
  refine (add_le_add hg le_rfl).trans (le_of_eq ?_)
  change _ + -entropy (x ⊠ d.hot X) (fun p => p.1 + p.2) = _
  rewrite [← hc, ← run_assoc, entropy_run, entropy_run, ← sub_eq_add_neg]
  refine congrArg₂ (· - ·) (congrArg (entropy _) (funext fun p => ?_))
    (congrArg (entropy _) (funext fun p => ?_))
  · change p.1.2 + p.2 - f p.1.1 = p.2 - (f p.1.1 - p.1.2)
    abel
  · change p.1.2 + p.2 = p.2 - (-p.1.2)
    abel

variable {ι : Type} {a b m n : ℕ}

section
omit [StateSpace.Facts]

private def foot (n : ℕ) (x : ComplexDigits m ι) : ComplexDigits n ι := fun i =>
  ((x i).1.place 0 n, (x i).2.place 0 n)

private theorem foot_add (h : n = a+b) (x : ComplexDigits a ι) (y : ComplexDigits b ι) :
    (ComplexDigits.chart a b h ι).symm (x,y) =
    foot n x + (ComplexDigits.chart a b h ι).symm (0, y) := by
  have p (x : Bits a) (y : Bits b) :
      (Bits.chart a b h).symm (x, y) =
      x.place 0 n + (Bits.chart a b h).symm (0, y) := by
    simp [Bits.chart_symm_apply]
  exact funext fun i => Prod.ext (p (x i).1 (y i).1) (p (x i).2 (y i).2)

private theorem foot_splice (h : n = a+b) (hm : m ≤ a) (x : ComplexDigits m ι) :
    foot n x = (ComplexDigits.chart a b h ι).symm (foot a x, 0) := by
  have p (x : Bits m) :
      x.place 0 n = (Bits.chart a b h).symm (x.place 0 a, 0) := by
    simp only [Bits.chart_symm_apply, map_zero, add_zero]
    rw [Bits.place_place (by omega)]
  exact funext fun i => Prod.ext (p (x i).1) (p (x i).2)

private theorem cost [Finite ι] {P Z : Type} [Alphabet P]
    (hm : m < a) (x : P → ComplexDigits a ι) (y : P → ComplexDigits m ι) (e : Equiv.Perm P)
    (he : ∀ p, x (e p) = x p + foot a (y p))
    (g : (ι → Bool × Bool) → Z) (f : P → Z)
    (h : ∀ p, f p = g (ComplexDigits.carry (x p) (foot a (y p)))) :
    shannon f ≤ 2 * Nat.card ι * Real.binEntropy (((2:ℝ)^(a-m))⁻¹) := by
  rw [funext h]
  refine le_trans (shannon_mono (.of_comp (g := g))) ?_
  refine ComplexDigits.carry_shannon_small _ _ e he ?_ ?_
  · gcongr
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ a-m by omega)
  · have hf (z : Bits m) : (z.place 0 a).frac ≤ ((2:ℝ)^(a-m))⁻¹ := by
      rw [Bits.frac, Bits.place_val (by omega), pow_zero, one_mul,
        div_le_iff₀ (by positivity)]
      rw [pow_sub₀ _ (by norm_num) hm.le]
      field_simp
      exact_mod_cast (ZMod.val_lt z).le
    exact fun _ _ => ⟨hf _, hf _⟩

end

variable [Finite ι]

private theorem low_defect (h : n = a+b) (hm : m < a)
    {y : d.A (ComplexDigits b ι)} (hy : Lower d.lo y) :
    defect (foot n) (d.cold (ComplexDigits m ι)) (d.capUpper (d.splice h (d.cold _) y)) ≤
    8 * (d.hi - d.lo) * (2 * Nat.card ι * Real.binEntropy (((2:ℝ)^(a-m))⁻¹)) := by
  refine (d.defect_capUpper_in ..).trans ?_
  let E := ComplexDigits.chart a b h ι
  let J := ComplexDigits m ι
  let P := (J × ComplexDigits a ι) × ComplexDigits b ι
  let g : P ⇝ P := (shear (foot a)).symm ⨷ idG
  let src : d.A P := d.cold _ ⊠ y
  let e : P ⇝ J ◇ ComplexDigits n ι := assocG ⨟ idG ⨷ E.symm
  have hs : run e src = d.cold J ⊠ d.splice h (d.cold _) y := by
    rw [show src = (d.cold J ⊠ d.cold _) ⊠ y by rw [← d.A.anchor_prod]]
    unfold e
    rw [run_seq, run_assoc, run_par, run_id]
    rfl
  have hg : run g src = src := by
    unfold src g
    rw [run_par, d.A.run_anchor, run_id]
  rewrite [← hs, defect_run, defect_run]
  conv => lhs; lhs; rw [← hg, defect_run]
  have low : Lower d.lo src := Lower.pack (lower_anchor d.A _) hy
  refine (sub_le_iff_le_add').mpr ?_
  refine (defect_le_perturb _ _ low (upper_anchor d.A _) d.ok).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by have := d.ok; positivity)
  refine cost hm (fun p : P => p.1.2) (fun p => p.1.1) g (fun _ => rfl)
    (fun c => E.symm (0, ComplexDigits.loadCarry b c)) _ ?_
  rintro ⟨⟨v,l⟩,u⟩
  change foot n v - E.symm (l + foot a v, u) - -E.symm (l,u) = _
  rw [sub_neg_eq_add, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  rw [add_comm (foot n v), foot_splice h hm.le, ComplexDigits.chart_symm_add, add_zero]
  symm
  rw [add_comm, (ComplexDigits.goodChart ..).add_symm]

private theorem high_defect (h : n = a+b) (hm : m < a)
    {r} (hr : n = m+r) {x : d.A (ComplexDigits m ι)} (hx : Lower d.lo x) :
    defect (ComplexDigits.cut a b) (d.capUpper (d.splice hr x (d.hot _))) (d.hot _) ≤
    8 * (d.hi - d.lo) * (2 * Nat.card ι * Real.binEntropy (((2:ℝ)^(a-m))⁻¹)) := by
  refine (d.defect_capUpper_out ..).trans ?_
  let E := ComplexDigits.chart a b h ι
  let S := (ComplexDigits.chart m r hr ι).symm
  let P := (ComplexDigits r ι ◇ ComplexDigits n ι) ◇ ComplexDigits m ι
  let main := fun q : ComplexDigits r ι ◇ ComplexDigits n ι => S (0, q.1) + q.2
  let src : d.A P := d.hot _ ⊠ x
  let e : P ⇝ ComplexDigits n ι ◇ ComplexDigits n ι := swapG ⨟ invG assocG ⨟ S ⨷ idG
  have hs : run e src = d.splice hr x (d.hot _) ⊠ d.hot _ := by
    unfold e src hot
    rw [run_seq, run_seq, run_swap, d.A.anchor_prod, ← run_assoc, run_inv, run_par, run_id]
    rfl
  have h0 : defect (fun p => (E (main p.1)).2) src (d.hot _) = 0 :=
    (defect_pack_src (fun q => (E (main q)).2) _ x _).trans
      (defect_eq_zero_of_caps _ (lower_anchor d.A _) (upper_anchor d.A _))
  rw [← hs, defect_run, ← zero_add (8 * _ * _), ← h0]
  have low : Lower d.lo src := Lower.pack (d.caps_hot _).lower hx
  refine (defect_le_perturb _ _ low (upper_anchor d.A _) d.ok).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by have := d.ok; positivity)
  let g : P ⇝ P := swapG ⨟ (shear (fun l => (0, foot n l))).symm ⨟ swapG
  refine cost hm (fun p : P => (E (main p.1)).1) Prod.snd g ?_ (ComplexDigits.loadCarry b) _ ?_
  · rintro ⟨⟨u,v⟩,l⟩
    change (E (S (0, u+0) + (v + foot n l))).1 = _
    rw [add_zero, ← add_assoc, (ComplexDigits.goodChart ..).add,
      foot_splice h hm.le, Equiv.apply_symm_apply]
  · rintro ⟨⟨u,v⟩,l⟩
    have split : S (l,u) + v = main (u,v) + E.symm (foot a l, 0) := by
      rw [foot_add hr, add_assoc, foot_splice h hm.le, add_comm]
    change (E (S (l,u) + v)).2 - (E (main (u,v))).2 =
      ComplexDigits.loadCarry b (ComplexDigits.carry (E (main (u,v))).1 (foot a l))
    rw [split]
    obtain ⟨⟨p,q⟩, he⟩ := E.symm.surjective (main (u,v))
    rw [← he, ComplexDigits.chart_symm_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      add_zero, add_sub_cancel_left]

open Filter Topology

variable {r : ℕ}

omit [StateSpace.Facts] [Finite ι] in
private theorem small_of_bound (t : ℕ → ℕ) (ht : Probe t) (r : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, r < t n → f n ^ 2 ≤ 2 * (d.hi - d.lo) *
      (8 * (d.hi - d.lo) * (2 * Nat.card ι *
        Real.binEntropy (((2:ℝ)^(t n-r))⁻¹)))) :
    Tendsto f filt (𝓝 0) := by
  have h₁ : Tendsto (fun n => t n - r) filt atTop :=
    tendsto_atTop.2 fun b => (ht.1.eventually (eventually_ge_atTop (b+r))).mono
      fun n hn => Nat.le_sub_of_add_le hn
  have h₂ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp h₁).inv_tendsto_atTop
  have h₃ := (Real.binEntropy_continuous.tendsto 0).comp h₂
  have hl := (((h₃.const_mul ((2:ℝ) * Nat.card ι)).const_mul
    (8 * (d.hi - d.lo))).const_mul (2 * (d.hi - d.lo))).sqrt
  simp only [Real.binEntropy_zero, mul_zero, Real.sqrt_zero] at hl
  exact squeeze_zero' (.of_forall hf)
    ((ht.1.eventually (eventually_gt_atTop r)).mono fun n hn =>
      Real.le_sqrt_of_sq_le (h n hn)) hl

/-- Landing near the image of any capped point. -/
theorem near_embed (x : d.A (Board r ι)) (hx : d.Capped x) :
    ∃ y : d.Pad ι,
      dist (d.embed x) y.val ≤ 12 * (d.hi - d.lo) * √(Nat.card ι) := by
  let f : d.Series ι := fun n => d.capUpper (d.grow x n)
  have hl n (hn : r ≤ n) : Lower d.lo (d.grow x n) := by
    rw [grow_eq _ hn]
    exact d.lower_extendDigits _ hx.lower
  have hd : ∀ᶠ n in filt,
      dist (f n) (d.grow x n) ≤ 12 * (d.hi - d.lo) * √(Nat.card ι) := by
    refine (eventually_large r).mono fun n hn => (d.dist_capUpper (hl n hn)).trans ?_
    rw [grow_eq _ hn]
    exact d.hot_to_extendDigits _ hx
  have hc n (hn : r ≤ n) : d.Capped (f n) := d.capped_capUpper (hl n hn)
  suffices hf : d.Fine f from
    ⟨hf.pad, (dist_comm ..).trans_le (le_of_tendsto (UL.Lim.dist hf.realizes (d.lim_embed x)) hd)⟩
  refine ⟨UL.Near.trans ⟨_, hd⟩ (d.grow_near x), (eventually_large r).mono hc, ?_⟩
  have hpos : 0 ≤ 2 * (d.hi - d.lo) := by have := d.ok; positivity
  constructor
  · intro t ht
    refine small_of_bound (ι := ι) d t ht r _ (fun _ => lowTest_nonneg ..) ?_
    intro n hn
    have := ht.2 n
    refine (displacement_sq_le (tiny n (t n) ι) (d.caps_cold _).lower
      (hc n (by omega)).upper d.ok).trans (mul_le_mul_of_nonneg_left ?_ hpos)
    unfold f
    rw [grow_eq _ (show r ≤ n by omega), extendDigits, splice_assoc d _ _ rfl]
    conv_rhs => rw [show t n - r = (n-r)-(n-t n) by omega]
    exact low_defect d _ (by omega)
      (d.lower_splice _ hx.lower (d.caps_hot _).lower)
  · intro t ht
    refine small_of_bound (ι := ι) d t ht r _ (fun _ => highTest_nonneg ..) ?_
    intro n hn
    have := ht.2 n
    refine (displacement_sq_le (coarse n (t n) ι) (hc n (by omega)).lower
      (d.caps_hot _).upper d.ok).trans (mul_le_mul_of_nonneg_left ?_ hpos)
    unfold f
    rw [grow_eq _ (show r ≤ n by omega), extendDigits]
    conv_rhs => rw [show t n - r = (n+t n)-(n-r+(r+r)) by omega]
    exact high_defect d (by omega) (by omega) _
      (d.lower_splice _ (d.caps_cold _).lower hx.lower)

theorem Ready.of_estimates : Ready where
  nonempty_pad d α _ :=
    let x := d.cold (Board 0 α)
    (d.near_embed x (d.caps_cold _)).nonempty
  cover := ⟨12, by norm_num, fun d => d.near_embed⟩

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
