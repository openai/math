module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Swatch

/-!
# Width from above and absolute costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Easel Filter Topology Finset

variable {I : Type} {U : UFrame I} {S : Scheme}

section pointwise

variable {d : Draft} {T : Tray} {A B : Tokens}

lemma weight_nonneg (Y : Badges) : 0 ≤ weight Y :=
  sum_nonneg fun x _ => x.pos.le

lemma load_nonneg (S : Scheme) (d : Draft) (A : Tokens) :
    0 ≤ load S d A :=
  add_nonneg (weight_nonneg _) (sum_nonneg fun _ _ => weight_nonneg _)

lemma variance_nonneg (S : Scheme) (d : Draft) (A : Tokens) :
    0 ≤ variance S d A :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma variance_mono (S : Scheme) (d : Draft) (h : A ⊆ B) :
    variance S d A ≤ variance S d B :=
  add_le_add
    (sum_le_sum_of_subset_of_nonneg (biUnion_subset_biUnion_of_subset_left _ h)
      (fun _ _ _ => sq_nonneg _))
    (sum_le_sum_of_subset_of_nonneg (biUnion_subset_biUnion_of_subset_left _ h)
      (fun _ _ _ => sq_nonneg _))

lemma variance_le {δ : ℚ} (h : ∀ x ∈ S.base d A, x.q ≤ δ)
    (k : ∀ g ∈ S.dust d A, weight g ≤ δ) :
    variance S d A ≤ δ * load S d A := by
  rw [load, weight, mul_add, mul_sum, mul_sum]
  refine add_le_add (sum_le_sum ?_) (sum_le_sum ?_)
  · intro x hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h x hx) x.pos.le
  · intro g hg
    rw [sq]
    exact mul_le_mul_of_nonneg_right (k g hg) (weight_nonneg g)

lemma Fine.variance_bound (f : Fine S d T) (a : A ⊆ T.kit.tokens) :
    variance S d A ≤ delta S d * load S d A := by
  refine variance_le ?_ fun g hg => (f.receipt.grains A a g hg).2
  intro x hx
  obtain ⟨t, ht, h⟩ := mem_biUnion.mp hx
  have i : x ∈ ink S d t := by rw [ink_eq]; exact Brush.paid_sub h
  exact (f.receipt.chips t (a ht) x i).2

lemma Fine.threshold (f : Fine S d T) (a : A ⊆ T.kit.tokens)
    {q : ℚ} (h : Aligned d.n q) :
    q ≤ A.width S.col ↔ q ≤ net S d A := by
  obtain ⟨lo, hi⟩ := f.receipt.width A a
  refine ⟨fun e => e.trans lo, fun e => ?_⟩
  by_contra! lt
  have k := h.sub (Aligned.width (fun _ u => (f.legible.n (a u)).le) S.col)
  have : net S d A < q :=
    hi.trans_le (le_sub_iff_add_le'.mp (k.mesh_le (sub_pos.mpr lt)))
  exact this.not_ge e

end pointwise

structure Smooth (U : UFrame I) (S : Scheme) (d : I → Draft) (T : I → Tray) : Prop where
  growing : Tendsto (fun i => (d i).n) U.f atTop
  fine : ∀ᶠ i in U.f, Fine S (d i) (T i)

private lemma from_above {f g : I → ℚ} {x : ℚ} (a : Tendsto f U.f (𝓝[≥] x))
    (h : ∀ q, ∀ᶠ i in U.f, q ≤ f i ↔ q ≤ g i) : Tendsto g U.f (𝓝[≥] x) := by
  rw [tendsto_nhdsWithin_iff] at a ⊢
  have le : ∀ᶠ i in U.f, x ≤ g i := by
    filter_upwards [h x, a.2] with i t e
    exact t.mp e
  exact ⟨tendsto_order.mpr
    ⟨fun _ hx => le.mono fun _ i => hx.trans_le i,
     fun q hq => by
       filter_upwards [h q, (tendsto_order.mp a.1).2 q hq] with i t e
       exact lt_of_not_ge (fun b => e.not_ge (t.mpr b))⟩,
    le⟩

namespace Smooth

variable {d : I → Draft} {T : I → Tray}
variable (h : Smooth U S d T)
include h

lemma threshold (q : ℚ) :
    ∀ᶠ i in U.f, ∀ A ⊆ (T i).kit.tokens,
      q ≤ A.width S.col ↔ q ≤ net S (d i) A := by
  filter_upwards [h.growing.eventually (Aligned.eventually_aligned q), h.fine] with i a f A k
  exact f.threshold k a

lemma width {A : I → Tokens} (a : ∀ᶠ i in U.f, A i ⊆ (T i).kit.tokens) (x : Col → ℚ) :
    HasWidth U S.face A x ↔ S.face.supports x ∧
      Tendsto (fun i => net S (d i) (A i)) U.f (𝓝[≥] (x S.col)) := by
  have test q : ∀ᶠ i in U.f, q ≤ (A i).width S.col ↔ q ≤ net S (d i) (A i) := by
    filter_upwards [a, h.threshold q] with i k test
    exact test _ k
  constructor
  · intro w
    exact ⟨w.supports, from_above
      (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_pi_nhds.mp w.tendsto S.col, w.le.mono (fun _ e => e S.col)⟩)
      test⟩
  · rintro ⟨support, t⟩
    obtain ⟨t₁, t₂⟩ := tendsto_nhdsWithin_iff.mp
      (from_above (g := fun i => (A i).width S.col) t
        (fun q => (test q).mono (fun _ e => e.symm)))
    have current : ∀ᶠ i in U.f, S.face.supports (A i).width := by
      filter_upwards [a, h.fine] with i k f c hc
      exact f.legible.width_support k (mt mem_singleton.mpr hc)
    refine ⟨support, current, ?_, tendsto_pi_nhds.mpr ?_⟩
    · filter_upwards [current, t₂] with i k e c
      by_cases n : c ∈ S.face
      · rw [mem_singleton.mp n]
        exact e
      rw [support _ n, k _ n]
    · intro c
      by_cases n : c ∈ S.face
      · rw [mem_singleton.mp n]
        exact t₁
      rw [support _ n]
      exact tendsto_const_nhds.congr' (current.mono fun _ k => (k _ n).symm)

end Smooth

lemma mesh_small : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (mesh (n : ℕ) : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)))
  · exact Eventually.of_forall fun n =>
      mul_nonneg (sq_nonneg _) (Rat.cast_nonneg.mpr (mesh_pos _).le)
  · filter_upwards [eventually_ge_atTop 8] with n hn
    have pos : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [Function.comp_apply, mesh, Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ pos (by positivity), one_mul]
    exact_mod_cast storyboard_scale hn

namespace Smooth

variable {d : I → Draft} {T : I → Tray}
variable (h : Smooth U S d T)
include h

lemma delta_small :
    Tendsto (fun i => ((d i).n : ℝ) ^ 2 * (delta S (d i) : ℝ)) U.f (𝓝 0) := by
  have t := (mesh_small.comp h.growing).const_mul (((2 : ℚ) + S.fan.val : ℚ) : ℝ)
  rw [mul_zero] at t
  refine t.congr (fun i => ?_)
  rw [Function.comp_apply, delta, Rat.cast_mul, mul_left_comm]

lemma variance_small {A : I → Tokens} (a : ∀ᶠ i in U.f, A i ⊆ (T i).kit.tokens)
    (r : Tendsto (fun i => (load S (d i) (A i) : ℝ) / ((d i).n : ℝ) ^ 2) U.f (𝓝 0)) :
    Tendsto (fun i => (variance S (d i) (A i) : ℝ)) U.f (𝓝 0) := by
  have t := h.delta_small.mul r
  rw [mul_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    Rat.cast_nonneg.mpr (variance_nonneg _ _ _)) ?_ t
  filter_upwards [h.fine, a, h.growing.eventually (eventually_gt_atTop 0)] with i f k hp
  have : 0 < ((d i).n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hp) _
  rw [mul_comm _ (delta S (d i) : ℝ), mul_assoc, mul_div_cancel₀ _ this.ne', ← Rat.cast_mul]
  exact Rat.cast_le.mpr (f.variance_bound k)

end Smooth
end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
