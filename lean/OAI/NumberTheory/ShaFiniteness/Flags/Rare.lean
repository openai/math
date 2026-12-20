module

public import OAI.NumberTheory.ShaFiniteness.Flags.Reading
import OAI.NumberTheory.ShaFiniteness.Flags.Rare.Middle
import OAI.NumberTheory.ShaFiniteness.Flags.Rare.Amp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X] {m : Meter X} {ρ : ℝ} {ι α : Type*}

namespace Rare

private lemma target (ht : m.Tensor) (h : 0 < ρ) (h' : ρ ≤ 1 / 4) :
    ∃ x y : TapeBits → Bool, Balanced x ∧ Balanced y ∧
      ρ ≤ prob (fun w => x w ≠ y w) ∧ prob (fun w => x w ≠ y w) ≤ 1 / 2 ∧
      dist (m.read x) (m.read y) ≤ 8 * √(rate X) * √√ρ := by
  have a : 1 ≤ 1 / (2 * √ρ) := by
    rw [le_div_iff₀ (by positivity)]
    have : √ρ ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    linarith
  obtain ⟨k,hk,k'⟩ := exists_nat_pow_near a (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ (by positivity), ← mul_assoc, ← pow_succ] at hk
  rw [div_lt_iff₀ (by positivity), pow_succ] at k'
  obtain ⟨x,y,hx,hy,p,d⟩ := square_pair ht (k+1) (n := 2^k) (by positivity)
    (by rw [pow_succ'])
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · rw [p, ← one_div, le_div_iff₀ (by positivity), mul_comm, ← Real.sq_sqrt h.le,
      ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hk 2).trans (by norm_num)
  · rw [p, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hh : (2:ℝ) ≤ 2^(k+1) := le_self_pow₀ (by norm_num) (by simp)
    nlinarith
  · rw [Nat.cast_pow, Nat.cast_ofNat] at d
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
    refine d.trans ?_
    rw [mul_pow (8*_ : ℝ), Real.sq_sqrt (Real.sqrt_nonneg _)]
    convert mul_le_mul_of_nonneg_left k'.le (sq_nonneg (4 * √(rate X))) using 1 <;> ring

/-- Mixes split flags; only chamber rules needed. -/
structure Mixer (m : Meter X) (mix : (ι → X) → X) : Prop where
  add : ∀ {x y : ι → X}, (∀ i, m.Ch Set.univ (x i)) → (∀ i, m.Ch Set.univ (y i)) →
    mix (fun i => cadd (x i) (y i)) = cadd (mix x) (mix y)
  gates : ∀ (g : ι → Gate) {x y : X}, m.Ch Set.univ x → m.Ch Set.univ y →
    dist (mix (fun i => m.act (g i) x)) (mix (fun i => m.act (g i) y)) = dist x y

variable {mix : (ι → X) → X} (hm : Mixer m mix)

include hm

private lemma mixer_bit (ht : m.Tensor)
    {r s : ι → TapeBits → Bool} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (s i))) ≤
      16 * √(rate X) * √√ρ := by
  rcases le_or_gt ρ 0 with h0 | h0
  · have e : r = s := by
      ext i w
      exact (not_not.mp ((prob_zero_iff
        (((hr i).isLocal.prod (hs i).isLocal).map (fun z => z.1 ≠ z.2))).mp
        (((h i).trans h0).antisymm (prob_nonneg _)) w))
    rw [e, dist_self]
    positivity
  rw [show (16:ℝ) = 8 + 8 by norm_num, add_mul, add_mul]
  rcases le_or_gt ρ (1/4) with h1 | h1
  · obtain ⟨x,y,hx,hy,p,p',d⟩ := target ht h0 h1
    choose t bt et et' using fun i => (hr i).exists_middle_bit (hs i)
      ((hx.isLocal.prod hy.isLocal).map (fun z => z.1 ≠ z.2)) p'
      ((h i).trans (by linarith))
    have step (r : ι → TapeBits → Bool) (hr : ∀ i, Balanced (r i))
        (e : ∀ i, prob (fun w => r i w ≠ t i w) = prob (fun w => x w ≠ y w)) :
        dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (t i))) ≤
          8 * √(rate X) * √√ρ := by
      choose g eg eg' using fun i => (hr i).exists_gate_bit (bt i) hx hy (e i)
      rw [← hm.gates g (m.ch_read hx (dependsOn_univ _))
        (m.ch_read hy (dependsOn_univ _))] at d
      simp_rw [fun i => m.act_read (g i) hx (hr i) (by simp [eg]),
        fun i => m.act_read (g i) hy (bt i) (by simp [eg'])] at d
      exact d
    exact (dist_triangle_right ..).trans (add_le_add (step _ hr et) (step _ hs et'))
  · have step (r : ι → TapeBits → Bool) (hr : ∀ i, Balanced (r i)) :
        dist (mix (fun i => m.read (r i))) (mix (fun _ => 0)) ≤
          8 * √(rate X) * √√ρ := by
      have hx := balanced_bit 0
      choose g eg using fun i => (hr i).exists_gate hx
      have d := hm.gates g (m.ch_read hx (dependsOn_univ _)) (m.ch_zero _)
      simp_rw [fun i => m.act_read (g i) hx (hr i) (by simp [eg]),
        Meter.act, gateAct_zero] at d
      rw [d]
      refine le_trans (b := √(rate X)) ?_ ?_
      · apply Real.le_sqrt_of_sq_le
        rw [← size, m.size_read_sq hx, Nat.card_eq_fintype_card,
          Fintype.card_bool, Nat.cast_ofNat]
        exact mul_le_of_le_one_right rate_nonneg
          ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
      · have hh : 1 / 8 ≤ √√ρ :=
          Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by linarith))
        rw [mul_right_comm]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
    exact (dist_triangle_right ..).trans (add_le_add (step _ hr) (step _ hs))

private lemma mixer_bits (ht : m.Tensor) (n : ℕ)
    {r s : ι → TapeBits → Fin n → Bool} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (s i))) ≤
      n * (16 * √(rate X) * √√ρ) := by
  induction n with
  | zero => simp [m.read_subsingleton]
  | succ n ih =>
      let e := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm
      have eq (r : ι → TapeBits → Fin (n+1) → Bool) (hr : ∀ i, Balanced (r i)) :
          mix (fun i => m.read (r i)) =
            cadd (mix (fun i => m.read (fun w => (e (r i w)).1)))
                 (mix (fun i => m.read (fun w => (e (r i w)).2))) := by
        rw [← hm.add
          (fun i => m.ch_read ((hr i).equiv e).fst (dependsOn_univ _))
          (fun i => m.ch_read ((hr i).equiv e).snd (dependsOn_univ _))]
        refine congrArg mix (funext fun i => (m.read_equiv (hr i) e).symm.trans ?_)
        exact m.read_prod (r := fun w => (e (r i w)).1) (s := fun w => (e (r i w)).2)
          ((hr i).equiv e)
      rw [eq _ hr, eq _ hs, Nat.cast_succ, add_mul, one_mul, add_comm (↑n * _ : ℝ)]
      refine (dist_cadd_le ..).trans (add_le_add
        (mixer_bit hm ht (fun i => ((hr i).equiv e).fst) (fun i => ((hs i).equiv e).fst) ?_)
        (ih (fun i => ((hr i).equiv e).snd) (fun i => ((hs i).equiv e).snd) ?_))
      all_goals
        intro i
        refine le_trans (prob_mono ?_) (h i)
        intro w ne eq
        exact ne (by rw [eq])

lemma Mixer.dist_le [Nonempty ι] (ht : m.Tensor)
    {r s : ι → TapeBits → α} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (s i))) ≤
      100 * √(rate X) * Real.log (Nat.card α) * √√ρ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨n,hn⟩ := (hr i).card_pow_two
  have := (hr i).finite
  obtain ⟨e⟩ : Nonempty (α ≃ (Fin n → Bool)) :=
    Finite.card_eq.mp (by simp [hn])
  simp_rw [← fun i => m.read_equiv (hr i) e, ← fun i => m.read_equiv (hs i) e]
  refine (mixer_bits hm ht n (fun i => (hr i).equiv e) (fun i => (hs i).equiv e)
    (by simpa)).trans ?_
  rw [hn, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have le : 16 ≤ 100 * Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  convert mul_le_mul_of_nonneg_right le
    (show 0 ≤ n * √(rate X) * √√ρ by positivity) using 1 <;> ring

end Rare

lemma Meter.Tensor.dist_read_le (ht : m.Tensor)
    {r s : TapeBits → α} (hr : Balanced r) (hs : Balanced s)
    (h : prob (fun w => r w ≠ s w) ≤ ρ) :
    dist (m.read r) (m.read s) ≤
      100 * √(rate X) * Real.log (Nat.card α) * √√ρ := by
  have hm : Rare.Mixer m (fun x : Unit → X => x ()) := {
    add := fun _ _ => rfl
    gates := fun _ {_ _} _ _ => dist_gateAct .. }
  exact hm.dist_le ht (fun _ => hr) (fun _ => hs) (fun _ => h)

end OAI.NumberTheory.ShaFiniteness
