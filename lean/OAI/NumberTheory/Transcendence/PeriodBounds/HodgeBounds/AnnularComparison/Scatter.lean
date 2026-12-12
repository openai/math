module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Bins

/-!
# Existence in the binning lemma for H.4

Classical second moment and AEP. Credits to manuscripts and earlier developments,
especially Entropic and Compression;
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Bins

open Filter Topology Real Compression OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Alphabet

variable [Digit] {X Y Z T : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] [Alphabet T]

section Estimate
/-!
Second moment bound for distance from uniform on output T. The density after
restriction to typical inputs. Most calculations as averages against tests.
-/

variable (p : X → Prop) [DecidablePred p]
open Classical

private def mass (u : X → T) (t : T) : ℝ :=
  (unif X).avg fun x => if p x then
    (if t = u x then (Nat.card T : ℝ) else 0) else 0

private lemma change_mass (u : X → T) (w : T → ℝ) :
    (unif T).avg (fun t => mass p u t * w t) =
      (unif X).avg (fun x => if p x then w (u x) else 0) := by
  simp only [mass, ← Law.avg_mul_const]
  rw [Law.avg_comm]
  refine Law.avg_congr fun x _ => ?_
  by_cases h : p x
  · simp only [ite_eq_left h, ite_mul, zero_mul, Law.avg_ite_eq, smul_eq_mul, weight_unif]
    have := Alphabet.card_pos T
    field_simp
  · simp [h]

private lemma error_mass (u : X → T) :
    error u ≤ (unif T).avg (fun t => |1 - mass p u t|) := by
  rw [error, Law.TV_comm, Law.TV_le_iff]
  intro q
  rw [Law.prob_map, Law.prob_eq, Law.prob_eq]
  let w (t : T) : ℝ := if q t then 1 else 0
  have e : (unif T).avg (fun t => mass p u t * w t) ≤
      (unif X).avg (fun x => w (u x)) := by
    rw [change_mass]
    apply Law.avg_mono
    intro x _
    split
    · exact le_rfl
    · unfold w; split <;> simp
  refine (sub_le_sub_left e _).trans ?_
  rw [← Law.avg_sub]
  refine Law.avg_mono _ fun t _ => ?_
  by_cases h : q t
  · simpa only [w, ite_eq_left h, mul_one] using le_abs_self (1 - mass p u t)
  · simp [w,h]

private lemma sq_error_mass (u : X → T) :
    error u ^ 2 ≤
      1 + (unif X).avg (fun x => if p x then mass p u (u x) - 2 else 0) := by
  refine (pow_le_pow_left₀ (error_nonneg _) (error_mass p u) 2).trans ?_
  refine (Law.sq_avg_le ..).trans_eq ?_
  have e (x : ℝ) : |1 - x| ^ 2 = 1 + x * (x - 2) := by rw [sq_abs]; ring
  simp only [e, Law.avg_add, Law.avg_const]
  rw [change_mass]

omit [Alphabet T] in
private lemma to_cell (u : X → T) (x : X) :
    mass p u (u x) ≤
      (Nat.card T : ℝ) * (unif X).prob (fun y => u x = u y) := by
  rw [Law.prob_eq, ← Law.avg_const_mul]
  apply Law.avg_mono
  intro y _
  split_ifs <;> simp

private lemma estimate {A : Type} (m : Law A) (u : A → X → T)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, p x → (Nat.card T : ℝ) *
      m.avg (fun a => (unif X).prob (fun y => u a x = u a y)) ≤ 1 + δ) :
    ∃ a, error (u a) ≤ √((unif X).prob (fun x => ¬ p x) + δ) := by
  obtain ⟨a, ha, k⟩ := Finset.exists_min_image m.supp (fun a => error (u a) ^ 2)
    (Law.nonempty _)
  refine ⟨a, Real.le_sqrt_of_sq_le ?_⟩
  rw [← m.avg_const (error (u a) ^ 2)]
  refine (m.avg_mono (fun b hb => (k b hb).trans (sq_error_mass p (u b)))).trans ?_
  rw [Law.avg_add, Law.avg_const, Law.avg_comm]
  rw [Law.prob_eq, ← (unif X).avg_const δ, ← Law.avg_add]
  nth_rw 1 [← (unif X).avg_const (1 : ℝ)]
  rw [← Law.avg_add]
  refine Law.avg_mono _ fun x _ => ?_
  by_cases hx : p x
  · simp only [hx, ite_true, not_true_eq_false, ite_false, Law.avg_sub, Law.avg_const]
    have e := m.avg_mono (fun b _ => to_cell p (u b) x)
    rw [Law.avg_const_mul] at e
    linarith [h x hx]
  · simpa [hx]

end Estimate

section Second

private lemma two (i j : Y) (ne : j ≠ i) :
    (unif (Y → T)).prob (fun a => a i = a j) = (Nat.card T : ℝ)⁻¹ := by
  classical
  rw [Law.prob_eq, ← map_unif (Equiv.piSplitAt i (fun _ => T)).symm,
    Law.avg_map, unif_prod, Law.avg_prod, Law.avg_comm]
  simp [Equiv.piSplitAt_symm_apply, ne]
  simp only [← Law.weight_eq, weight_unif, Law.avg_const]

variable (f : X → Y) (g : X → Z)

private lemma bound (hg : Fair g) (x : X) :
    (unif (Y → T)).avg (fun a =>
      (unif X).prob (fun y => (a (f x), g x) = (a (f y), g y))) ≤
      (Nat.card (T × Z) : ℝ)⁻¹ +
      ((unif X).map (fun y => (f y, g y))).weight (f x, g x) := by
  classical
  simp_rw [Law.prob_eq]
  rw [Law.avg_comm, Nat.card_prod, Nat.cast_mul, mul_inv,
    ← weight_unif (g x), ← hg, Law.weight_map, Law.weight_map,
    Law.prob_eq, Law.prob_eq, ← Law.avg_const_mul, ← Law.avg_add]
  refine Law.avg_mono _ fun y _ => ?_
  by_cases h : g y = g x
  · by_cases k : f y = f x
    · simp [h,k]
    · simp only [Prod.mk.injEq, h, and_true, ite_eq_left, ite_eq_right k, mul_one, add_zero]
      rw [← Law.prob_eq, two _ _ k]
  · simp [h,Ne.symm h]

end Second

variable {r : ℝ}

lemma digit_cost : 0 < log (Digit.val : ℝ) :=
  log_pos (by exact_mod_cast Digit.prime.one_lt)

lemma out_bounds (hr : 0 ≤ r) (b : ℕ) :
    width (Out r b) ≤ b * r ∧ b * r - log (Digit.val : ℝ) ≤ width (Out r b) := by
  have h := digit_cost
  rw [Out, width, Nat.card_fin, Nat.cast_pow, log_pow]
  refine ⟨(le_div_iff₀ h).mp (Nat.floor_le (by positivity)), ?_⟩
  have k := (div_lt_iff₀ h).mp
    (Nat.lt_floor_add_one ((b * r) / log (Digit.val : ℝ)))
  linarith

omit [Alphabet Y] in
private lemma aep (s : X → Y) {d : ℝ} (hd : d < shannon s) :
    Tendsto (fun b : ℕ => (unif (Str X b)).prob
      (fun x => ¬ b * d ≤ info (words s b) x)) atTop (𝓝 0) := by
  have h := (loss_words s).div_const (shannon s - d)
  rw [zero_div] at h
  refine squeeze_zero' (.of_forall fun _ => Law.prob_nonneg ..) ?_ h
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [div_div, le_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr hd))]
  unfold loss
  apply Law.prob_markov _ _ (fun _ _ => abs_nonneg _)
  intro x _ hx
  exact (show _ ≤ -(info (words s b) x - _) by linarith).trans (neg_le_abs _)

lemma scatter_positive (f : X → Y) (g : X → Z) (hg : Fair g)
    (hr : 0 ≤ r) (hlt : r < (unif X).CE f g) :
    ∃ a : Parts Y r, Good f g a := by
  classical
  let s := fun x => (f x, g x)
  change r < shannon s - shannon g at hlt
  rw [hg.shannon, lt_sub_iff_add_lt] at hlt
  obtain ⟨d,hd,hd'⟩ := exists_between hlt
  let p (b : ℕ) (x : Str X b) := b * d ≤ info (words s b) x
  let δ (b : ℕ) := exp (-(b * (d - (r + width Z))))
  have main (b : ℕ) :
      ∃ a : Str Y b → Out r b,
        error (fun x => (a (words f b x), words g b x)) ≤
          √((unif (Str X b)).prob (fun x => ¬ p b x) + δ b) := by
    apply estimate (p b) (unif _) _ (exp_pos _).le
    intro x hx
    let C := Out r b × Str Z b
    have cp : 0 < (Nat.card C : ℝ) := by exact_mod_cast Alphabet.card_pos C
    have wc : width C ≤ b * (r + width Z) := by
      rw [width_prod, width_word, mul_add]
      exact add_le_add_left (out_bounds hr b).1 _
    refine (mul_le_mul_of_nonneg_left
      (bound _ _ (hg.words b) x) cp.le).trans ?_
    rw [mul_add, mul_inv_cancel₀ cp.ne']
    refine add_le_add le_rfl ?_
    let e := wordProd Y Z b
    let w := words s b
    change (Nat.card C : ℝ) * ((unif _).map (fun y => e (w y))).weight (e (w x)) ≤ δ b
    have wx := Law.map_pos (unif _) w (mem_supp_unif x)
    rw [← Law.map_map, Law.weight_map_of_injective _ e.injective]
    rw [← log_le_log_iff (mul_pos cp wx) (exp_pos _),
      log_mul cp.ne' wx.ne', log_exp]
    change width C + _ ≤ _
    change b * d ≤ -log (((unif _).map w).weight (w x)) at hx
    linarith
  choose a k using main
  have lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hd))
  have hill := ((aep s hd').add lim).sqrt
  rw [add_zero, sqrt_zero] at hill
  exact ⟨a, squeeze_zero (fun _ => error_nonneg _) k hill⟩

lemma out_zero (b : ℕ) : Nat.card (Out 0 b) = 1 := by
  simp [Out]

omit [Alphabet Y] in
lemma scatter_zero (f : X → Y) (g : X → Z) (hg : Fair g) :
    ∃ a : Parts Y 0, Good f g a := by
  let z (b : ℕ) : Out 0 b := Classical.ofNonempty
  refine ⟨fun b _ => z b, tendsto_const_nhds.congr fun b => ?_⟩
  let := (Nat.card_eq_one_iff_unique.mp (out_zero b)).1
  let e : Str Z b ≃ Out 0 b × Str Z b :=
    ⟨Prod.mk (z b), Prod.snd, fun _ => rfl, fun _ => Prod.ext (Subsingleton.elim ..) rfl⟩
  exact (Law.TV_eq_zero _ _ |>.mpr ((fair_equiv e).comp (hg.words b))).symm

lemma out_rate (hr : 0 ≤ r) :
    Tendsto (fun b => width (Out r b) / b) atTop (𝓝 r) := by
  have lim := tendsto_const_nhds (x := r) |>.sub
    (tendsto_const_div_atTop_nhds_zero_nat (log (Digit.val : ℝ)))
  rw [sub_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    rw [sub_div' (c := (b:ℝ)) (by positivity), mul_comm r]
    exact div_le_div_of_nonneg_right (out_bounds hr b).2 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact (div_le_iff₀' (by positivity)).mpr (out_bounds hr b).1

/-! ### Exact correction -/

open Equiv

omit [Alphabet Y] in
private lemma matchTV (f g : X → Y) :
    ∃ σ : Perm X, (∀ x, f x = g x → σ x = x) ∧
      changed f (g ∘ σ) ≤ ((unif X).map f).TV ((unif X).map g) := by
  classical
  let S := {σ : Perm X | ∀ x, f x = g x → σ x = x}
  let A := fun (σ : Perm X) => {x | f x = g (σ x)}
  obtain ⟨σ,h,m⟩ := S.toFinite.exists_maximalFor A S ⟨1, fun _ _ => rfl⟩
  change (∀ x, f x = g x → σ x = x) at h
  have dis (a b : X) (ha : f a ≠ g (σ a)) (hb : f b ≠ g (σ b)) :
      f a ≠ g (σ b) := by
    let τ := (swap a b).trans σ
    have good x (e : f x = g (σ x)) : τ x = σ x := by
      have xa : x ≠ a := by rintro rfl; exact ha e
      have xb : x ≠ b := by rintro rfl; exact hb e
      exact congrArg σ (swap_apply_of_ne_of_ne xa xb)
    have ts : τ ∈ S := fun x e =>
      (good x (by rw [h x e, e])).trans (h x e)
    have eq : A τ ≤ A σ := m ts (by
      intro x e
      change f x = g (τ x)
      rw [good x e]
      exact e)
    intro e
    have k : f a = g (τ a) := by simpa [τ] using e
    exact ha (eq k)
  refine ⟨σ,h,?_⟩
  have e : (unif X).map (fun x => g (σ x)) = (unif X).map g := by
    rw [← Law.map_map, map_unif]
  let p y := ∃ a, f a ≠ g (σ a) ∧ f a = y
  rw [← e]
  refine le_trans ?_ (Law.prob_sub_le_TV _ _ p)
  rw [Law.prob_map, Law.prob_map, changed, Law.prob_eq,
    Law.prob_eq, Law.prob_eq, ← Law.avg_sub]
  refine Law.avg_mono _ fun x _ => ?_
  by_cases hx : f x = g (σ x)
  · simp [hx]
  · have l : p (f x) := ⟨x,hx,rfl⟩
    have r : ¬ p (g (σ x)) := by rintro ⟨a,ha,hax⟩; exact dis a x ha hx hax
    simp [l,r,hx]

lemma rebalance (f : X → Y) (d : Nat.card Y ∣ Nat.card X) :
    ∃ g, Fair g ∧ changed f g ≤ error f := by
  obtain ⟨k,hk⟩ := exists_fair d
  obtain ⟨σ,-,h⟩ := matchTV f k
  rw [hk] at h
  exact ⟨_,hk.comp (fair_equiv σ),h⟩

lemma patch {f g : X → Y} (hf : Fair f) (hg : Fair g) :
    ∃ σ : Perm X, (∀ x, f x = g x → σ x = x) ∧ ∀ x, f x = g (σ x) := by
  obtain ⟨σ,a,h⟩ := matchTV f g
  rw [hf, hg, Law.TV_self] at h
  exact ⟨σ,a,fun x => by
    by_contra k
    exact (not_lt_of_ge h) ((Law.prob_pos ..).mpr ⟨x,mem_supp_unif _,k⟩)⟩

private lemma patch_pair {f : X → Y} {g : X → Z} (hf : Fair f) (hg : Fair g)
    (d : Nat.card (Y × Z) ∣ Nat.card X) :
    ∃ σ : Perm X, Fair (fun x => (f (σ x), g x)) ∧
      changed σ id ≤ error (fun x => (f x, g x)) := by
  obtain ⟨k,hk,h⟩ := rebalance (fun x => (f x, g x)) d
  obtain ⟨σ,u,u'⟩ := patch (fair_fst.comp hk) hf
  obtain ⟨τ,v,v'⟩ := patch hg (fair_snd.comp hk)
  refine ⟨τ.trans σ, ?_, le_trans ?_ h⟩
  · have e (x : X) : (f ((τ.trans σ) x), g x) = k (τ x) :=
      Prod.ext (u' _).symm (v' _)
    simp_rw [e]
    exact hk.comp (fair_equiv τ)
  · refine Law.prob_mono _ fun x _ hx he => hx ?_
    exact (congrArg σ (v x (congrArg Prod.snd he))).trans (u x (congrArg Prod.fst he.symm))

lemma error_le (f : X → Y) {g : X → Y} (hg : Fair g) : error f ≤ changed f g := by
  rw [error, ← hg]
  exact Law.TV_coupled ..

private lemma coarse {f : X → Y} {g : X → Z} {σ : Perm X}
    (h : Fair (fun x => (f (σ x), g x))) {u : Z → T} (hu : Fair u) :
    Fair (fun x => (f (σ x), u (g x))) ∧
      error (fun x => (f x, u (g x))) ≤ changed σ id := by
  have e : Fair (fun x => (f (σ x), u (g x))) := (fair_id.prod hu).comp h
  refine ⟨e, (error_le _ e).trans (Law.prob_mono _ fun x _ hx he => hx ?_)⟩
  exact Prod.ext (congrArg f he.symm) rfl

variable {f : X → Y} {g : X → Z}

private lemma pairwise (hg : Fair g) {a : Parts Y r}
    (ha : Marginal f g a)
    (d : ∀ b, Nat.card (Out r b) * Nat.card (Str Z b) ∣ Nat.card (Str X b)) :
    Pairwise f g a := by
  choose σ fair small using fun b =>
    patch_pair (ha.shortFair b) (hg.words b) (by simpa only [Nat.card_prod] using d b)
  exact ⟨σ, squeeze_zero (fun _ => Law.prob_nonneg ..) small ha.good, fair,
    fun b _ _ _ => coarse (fair b)⟩

lemma error_first (hf : Fair f) (g : X → Z) (u : Y → T) :
    error u ≤ error (fun x => (u (f x), g x)) := by
  refine le_trans ?_ (Law.TV_map_le _ _ Prod.fst)
  rw [fair_fst, Law.map_map]
  rw [error, ← hf, Law.map_map]

private lemma error_change (f f' : X → Y) (g : X → Z) :
    error (fun x => (f' x, g x)) ≤ changed f f' + error (fun x => (f x, g x)) := by
  refine (Law.TV_triangle _ ((unif X).map fun x => (f x,g x)) _).trans
    (add_le_add ((Law.TV_coupled ..).trans ?_) le_rfl)
  exact Law.prob_mono _ fun x _ hx he => hx (Prod.ext he.symm rfl)

private lemma marginal (hf : Fair f)
    (d : ∀ b, Nat.card (Out r b) ∣ Nat.card (Str Y b))
    (a : Parts Y r) (ha : Good f g a) :
    ∃ a' : Parts Y r, Marginal f g a' ∧
      Tendsto (fun b => changed (a b) (a' b)) atTop (𝓝 0) ∧
      Tendsto (fun b => changed (shorter f a b) (shorter f a' b)) atTop (𝓝 0) := by
  choose u k h using fun b => rebalance (a b) (d b)
  have e : Tendsto (fun b => changed (a b) (u b)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Law.prob_nonneg ..)
      (fun b => (h b).trans (error_first (hf.words b) (words g b) _)) ha
  have e' : Tendsto (fun b => changed (shorter f a b) (shorter f u b)) atTop (𝓝 0) := by
    refine e.congr fun b => ?_
    rw [changed, ← hf.words b, Law.prob_map]
    rfl
  refine ⟨u, ⟨?_, k, fun b => (k b).comp (hf.words b)⟩, e, e'⟩
  have l := e'.add ha
  rw [add_zero] at l
  exact squeeze_zero (fun _ => error_nonneg _) (fun _ => error_change ..) l

lemma dvd (h : width X ≤ width Y) : Nat.card X ∣ Nat.card Y :=
  Cut.card_cell_dvd
    (X := X × Y)
    { K := Y, C := X, chart := prodComm .. }
    { K := X, C := Y, chart := .refl _ } h

omit [Digit] in
theorem theoremBins : Claims := by
  intro _ X₀ Y₀ Z₀ _ _ _ s t hs ht R hr
  have R0 : 0 ≤ R := hr.elim (fun h => h.ge) (fun h => h.1.le)
  have h : R + shannon t ≤ shannon (fun x => (s x,t x)) := by
    rcases hr with rfl|h
    · rw [zero_add]
      exact shannon_mono (fun _ _ e => congrArg Prod.snd e)
    · exact le_sub_iff_add_le.mp h.2.le
  have d (b : ℕ) : Nat.card (Out R b) ∣ Nat.card (Str Y₀ b) := by
    apply dvd
    rw [width_word, ← hs.shannon]
    exact (out_bounds R0 b).1.trans
      (mul_le_mul_of_nonneg_left
        (add_le_add_iff_right _ |>.mp (h.trans (shannon_pair_le ..))) (by positivity))
  have d' (b : ℕ) : Nat.card (Out R b) * Nat.card (Str Z₀ b) ∣ Nat.card (Str X₀ b) := by
    rw [← Nat.card_prod]
    apply dvd
    rw [width_prod, width_word, width_word, ← ht.shannon]
    refine (add_le_add (out_bounds R0 b).1 le_rfl).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.trans (shannon_le_width _)) (by positivity)
  obtain ⟨a,k⟩ : ∃ a : Parts Y₀ R, Good s t a := by
    rcases hr with rfl|l
    · exact scatter_zero _ _ ht
    · exact scatter_positive _ _ ht R0 l.2
  obtain ⟨u,hu,-⟩ := marginal hs d a k
  exact ⟨h, d, d', out_rate R0, by rintro rfl; exact out_zero,
    ⟨u,hu⟩, marginal hs d, fun _ ha => pairwise ht ha d'⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Bins
