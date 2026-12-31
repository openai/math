module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Defs
public import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# The slit of a contact path is saturated
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ] {M : Λ}
  {a b c i j s t : ℝ}

omit [BT Λ] in
theorem gap_of_le {A B : Λ} (h : A ≤ B) : gap B A = rk B - rk A := by
  rw [gap, inf_eq_right.mpr h]

private theorem additive (f : ℝ → ℝ) (h : ∀ a, 0 ≤ f a)
    (add : ∀ {a b}, 0 ≤ a → 0 ≤ b → f (a+b) = f a + f b)
    (ha : 0 ≤ a) : f a = a * f 1 := by
  have mono {x y} (hx : 0 ≤ x) (hy : x ≤ y) : f x ≤ f y := by
    rw [← add_sub_cancel x y, add hx (sub_nonneg.mpr hy)]
    exact le_add_of_nonneg_right (h _)
  have f0 : f 0 = 0 := by simpa using (add (a:=0) (b:=0) le_rfl le_rfl)
  have fn (n : ℕ) {x} (hx : 0 ≤ x) : f (n*x) = n * f x := by
    induction n with
    | zero => simp [f0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add (by positivity) hx, ih, add_mul, one_mul]
  by_contra hn
  obtain ⟨n,hN⟩ := exists_lt_nsmul (abs_pos.mpr (sub_ne_zero.mpr hn)) (f 1)
  let m := ⌊(n:ℝ)*a⌋₊
  have hm : (m:ℝ) ≤ n*a := Nat.floor_le (by positivity)
  have hm' : (n:ℝ)*a ≤ m+1 := (Nat.lt_floor_add_one _).le
  have e : f m = m * f 1 := by simpa using fn m zero_le_one
  have h1 := mono (by positivity) hm
  have h2 := mono (by positivity) hm'
  rw [e, fn n ha] at h1
  rw [fn n ha, add (by positivity) zero_le_one, e] at h2
  have h3 := mul_le_mul_of_nonneg_right hm (h 1)
  have h4 := mul_le_mul_of_nonneg_right hm' (h 1)
  rw [nsmul_eq_mul, ← abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity), ← abs_mul, lt_abs] at hN
  rcases hN with hn' | hn' <;> linarith

namespace Slit

variable {K : ℝ → Λ} (h : Slit M K)
include h

theorem anti (ha : 0 ≤ a) (hab : a ≤ b) : K b ≤ K a :=
  le_sup_left.trans (h.short ha hab).le

theorem le (ha : 0 ≤ a) : K a ≤ M := (h.anti le_rfl ha).trans h.zero.le

theorem lower (ha : 0 ≤ a) : shift M (-a) ≤ K a :=
  le_sup_right.trans (h.short ha le_rfl).le

theorem delay' (ha : 0 ≤ a) (hc : 0 ≤ c) :
    M ⊓ shift (K (a+c)) c = K a := by
  simpa [shift_inf,inf_comm] using congrArg (fun B => shift B c) (h.delay ha hc)

theorem linear (ha : 0 ≤ a) : gap M (K a) = a * size M K := by
  refine additive (fun x => gap M (K x)) (fun _ => gap_nonneg ..) ?_ ha
  intro x y hx hy
  rw [gap_of_le (h.le (add_nonneg hx hy)), gap_of_le (h.le hx), gap_of_le (h.le hy)]
  have H := rk_sup_add_rk_inf (K (x+y)) (shift M (-y))
  rw [h.short hy (le_add_of_nonneg_left hx), h.delay hx hy, rk_shift, rk_shift] at H
  linarith

/-- Bounded comparison implies asymptotic comparison. -/
theorem size_le {N : Λ} {J : ℝ → Λ} (k : Slit N J)
    (H : ∀ a, 0 ≤ a → shift (J a) c ≤ K a) :
    size M K ≤ size N J := by
  by_contra! he
  obtain ⟨n,hn⟩ := exists_lt_nsmul (sub_pos.mpr he)
    (rk M - rk N - BT.mass Λ * c)
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have ht := rk_mono (H n hn')
  rw [rk_shift] at ht
  rw [nsmul_eq_mul, mul_sub, ← h.linear hn', ← k.linear hn',
    gap_of_le (h.le hn'), gap_of_le (k.le hn')] at hn
  linarith

end Slit

namespace Reach
variable {L : ℝ → ℝ → Λ} (h : Reach M L)
include h

theorem le (hj : 0 ≤ j) (ht : 0 ≤ t) : L j t ≤ M :=
  (h.clip hj le_rfl ht).ge.trans inf_le_left

theorem move_clip (hi : 0 ≤ i) (hij : i ≤ j) (ht : 0 ≤ t) :
    shift (L i t) (-((j-i)*t)) ≤ L j t := by
  rw [shift_le_iff,neg_neg,← h.clip hi hij ht]
  exact inf_le_right

theorem lower (hj : 0 ≤ j) (ht : 0 ≤ t) : shift M (-(j*t)) ≤ L j t := by
  simpa only [h.zero t ht, sub_zero] using h.move_clip le_rfl hj ht

theorem anti (hi : 0 ≤ i) (hij : i ≤ j) (ht : 0 ≤ t) : L j t ≤ L i t := by
  rw [← h.clip hi hij ht]
  refine le_inf (h.le (hi.trans hij) ht) ?_
  simpa using shift_mono (le_refl (L j t)) (mul_nonneg (sub_nonneg.mpr hij) ht)

theorem interior (hj : 0 ≤ j) (hs : 0 ≤ s) (hst : s ≤ t)
    {u : ℝ} (hu : 0 ≤ u) (hc : c ≤ u*t) :
    M ⊓ shift (L j t) c ≤ shift (L j s) (u*s) := by
  rcases le_total u j with hj' | hj'
  · have hi := sub_nonneg.mpr hj'
    have hij := sub_le_self j hu
    refine (inf_le_inf_left M (shift_mono le_rfl hc)).trans ?_
    rw [← sub_sub_cancel j u, h.clip hi hij (hs.trans hst)]
    exact (h.nest hi hs hst).trans ((h.clip hi hij hs).ge.trans inf_le_right)
  · apply inf_le_left.trans
    rw [le_shift_iff]
    exact (shift_mono le_rfl (neg_le_neg (mul_le_mul_of_nonneg_right hj' hs))).trans (h.lower hj hs)

variable [RankCC Λ]
open Filter Topology
open scoped RankMetric

omit h in
theorem isGLB (M : Λ) (L : ℝ → ℝ → Λ) (j a : ℝ) :
    IsGLB (Set.range fun t => L j (max t 0) ⊔ shift M (-a)) (slit M L j a) := by
  let : Nonempty Λ := ⟨M⟩
  let := Ranked.conditionallyCompleteLattice Λ
  refine Classical.epsilon_spec ?_
  exact ⟨_, isGLB_ciInf ⟨shift M (-a), by rintro _ ⟨_,rfl⟩; exact le_sup_right⟩⟩

omit h in
theorem le_slit {A : Λ} :
    A ≤ slit M L j a ↔ ∀ t, 0 ≤ t → A ≤ L j t ⊔ shift M (-a) := by
  constructor
  · intro e t ht
    simpa only [max_eq_left ht] using e.trans
      ((isGLB M L j a).1 (Set.mem_range_self t))
  · intro H
    apply (isGLB M L j a).2
    rintro _ ⟨_,rfl⟩
    exact H _ (le_max_right ..)

omit h in
theorem slit_le (M : Λ) (L : ℝ → ℝ → Λ) (j a : ℝ) (ht : 0 ≤ t) :
    slit M L j a ≤ L j t ⊔ shift M (-a) := le_slit.mp le_rfl t ht

theorem slit_tendsto [MetricSpace Λ] [RankMetric Λ] (hj : 0 ≤ j) (a : ℝ) :
    Tendsto (fun t => L j t ⊔ shift M (-a)) atTop (𝓝 (slit M L j a)) := by
  refine (tendsto_atTop_isGLB ?_ (isGLB M L j a)).congr' ?_
  · intro s t hst
    exact sup_le_sup (h.nest hj (le_max_right s 0) (max_le_max hst le_rfl)) le_rfl
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [max_eq_left ht]

theorem slit_anti (hi : 0 ≤ i) (hij : i ≤ j) (a : ℝ) :
    slit M L j a ≤ slit M L i a :=
  le_slit.mpr fun _ ht => (slit_le M L j a ht).trans (sup_le_sup (h.anti hi hij ht) le_rfl)

theorem slit_end (hj : 0 ≤ j) (ht : 0 ≤ t) (ha : j*t ≤ a) :
    slit M L j a ≤ L j t :=
  (slit_le M L j a ht).trans (sup_le le_rfl
    ((shift_mono le_rfl (neg_le_neg ha)).trans (h.lower hj ht)))

omit h [RankCC Λ] in
private theorem tiny {X Y : Λ} {s : ℝ} (hs : 0 ≤ s)
    (H : ∀ u > 0, X ≤ shift Y (u*s)) : X ≤ Y := by
  refine gap_nonpos.mp ?_
  by_contra! he
  obtain ⟨n,hn⟩ := exists_lt_nsmul he (BT.mass Λ * s)
  rw [nsmul_eq_mul] at hn
  have hn' : (0:ℝ) < n := pos_of_mul_pos_left
    (lt_of_le_of_lt (mul_nonneg BT.mass_nonneg hs) hn) he.le
  have h := gap_mono_left (H (n:ℝ)⁻¹ (by positivity)) Y
  have ht : Y ≤ shift Y ((n:ℝ)⁻¹*s) := by
    simpa using shift_mono (le_refl Y) (mul_nonneg (inv_nonneg.mpr hn'.le) hs)
  rw [gap_of_le ht, rk_shift, add_sub_cancel_left] at h
  apply hn.not_ge
  refine (mul_le_mul_of_nonneg_left h hn'.le).trans_eq ?_
  rw [mul_left_comm, ← mul_assoc (n:ℝ), mul_inv_cancel₀ hn'.ne', one_mul]

private theorem sat (hj : 0 ≤ j) (ha : 0 ≤ a) :
    M ⊓ shift (slit M L j (a+c)) c ≤ slit M L j a := by
  refine le_slit.mpr fun s hs => tiny hs (fun u hu => ?_)
  let t := max s (c/u)
  have hst : s ≤ t := le_max_left ..
  have hc : c ≤ u*t := (div_le_iff₀' hu).mp (le_max_right ..)
  refine (inf_le_inf_left M (shift_mono (slit_le M L j _ (hs.trans hst)) le_rfl)).trans ?_
  have : shift M (-a) ≤ M := by simpa using shift_mono (le_refl M) (neg_nonpos.mpr ha)
  rw [shift_sup, shift_shift, show -(a+c)+c = -a by ring,
    ← inf_sup_assoc_of_le _ this, shift_sup]
  refine sup_le_sup (h.interior hj hs hst hu.le hc) ?_
  simpa using shift_mono (le_refl (shift M (-a))) (mul_nonneg hu.le hs)

theorem isSlit (hj : 0 ≤ j) : Slit M (slit M L j) := by
  have le (a) (ha : 0 ≤ a) : slit M L j a ≤ M :=
    (h.slit_end hj (le_refl 0) (by simpa)).trans (h.le hj le_rfl)
  refine ⟨le_antisymm (le 0 le_rfl) (le_slit.mpr fun _ _ => by simp), ?_, ?_⟩
  · intro a b _ hab
    let := Ranked.metricSpace Λ
    refine tendsto_nhds_unique ((h.slit_tendsto hj b).sup_nhds tendsto_const_nhds)
      ((h.slit_tendsto hj a).congr (fun t => ?_))
    rw [sup_assoc,sup_eq_right.mpr (shift_mono (le_refl M) (neg_le_neg hab))]
  · intro a c ha hc
    refine le_antisymm ?_ (le_inf ?_ (shift_mono (le _ ha) le_rfl))
    · rw [le_shift_iff, neg_neg, shift_inf, shift_shift, neg_add_cancel, shift_zero, inf_comm]
      exact h.sat hj ha
    · refine le_slit.mpr fun t ht => ?_
      refine (shift_mono (slit_le M L j a ht) le_rfl).trans ?_
      rw [shift_sup,shift_shift,← neg_add]
      exact sup_le_sup (by simpa using shift_mono (le_refl (L j t)) (neg_nonpos.mpr hc)) le_rfl

omit h in
theorem slit_compare {N : Λ} {R : ℝ → ℝ → Λ}
    (hm : shift M c ≤ N) (hl : ∀ t, 0 ≤ t → shift (L i t) c ≤ R j t) (a : ℝ) :
    shift (slit M L i a) c ≤ slit N R j a := by
  refine le_slit.mpr fun t ht => (shift_mono (slit_le M L i a ht) le_rfl).trans ?_
  rw [shift_sup, shift_shift, add_comm, ← shift_shift]
  exact sup_le_sup (hl t ht) (shift_mono hm le_rfl)

end Reach

theorem Slit.cross {K J : ℝ → Λ} (h : Slit M K)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hj : shift (J (a+c)) (-c) ≤ K (a+c)) :
    M ⊓ J (a+c) ≤ K a := by
  rw [← h.delay' ha hc]
  exact inf_le_inf le_rfl (le_shift_iff.mpr hj)

end OAI.NumberTheory.Langlands.LatticeModifications.Pane
