module
import Mathlib.Analysis.Normed.Ring.Lemmas

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stability of exact division for a single divisor under small perturbations
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open IsUltrametricDist Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc

lemma correction {A B : Type} [NormedAddCommGroup A] [IsUltrametricDist A]
    [CompleteSpace A] [NormedAddCommGroup B]
    (f : A →+ B) (c : Continuous f) {C q : ℝ} (hc : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1) (b : B)
    (h : ∀ z, ∃ w, ‖w‖ ≤ C*‖b - f z‖ ∧ ‖(b - f z) - f w‖ ≤ q*‖b - f z‖) :
    ∃ a, ‖a‖ ≤ C*‖b‖ ∧ f a = b := by
  choose w low drop using h
  let z : ℕ → A := Nat.rec 0 (fun _ a => a + w a)
  have step n : z (n + 1) = z n + w (z n) := rfl
  have e n : ‖b - f (z n)‖ ≤ q ^ n*‖b‖ := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [step, map_add, ←sub_sub, pow_succ', mul_assoc]
      exact (drop _).trans (mul_le_mul_of_nonneg_left ih hq)
  have g n : ‖w (z n)‖ ≤ C*‖b‖*q ^ n :=
    (low _).trans ((mul_le_mul_of_nonneg_left (e n) hc).trans (by ring_nf; exact le_rfl))

  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f:=z) q (C*‖b‖) hq' (fun n => by
      rw [step, dist_comm, dist_eq_norm, add_sub_cancel_left]; exact g n))
  refine ⟨a, le_of_tendsto ha.norm (.of_forall ?_), ?_⟩
  · intro n
    induction n with
    | zero => rw [show z 0 = 0 from rfl, norm_zero]; positivity
    | succ n ih =>
      rw [step]
      exact (norm_add_le_max ..).trans (max_le ih ((g _).trans
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq hq'.le))))
  · have t := le_of_tendsto_of_tendsto'
      ((tendsto_const_nhds (x:=b)).sub ((c.tendsto _).comp ha)).norm
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const ‖b‖) e
    symm; simpa [sub_eq_zero] using t

variable {A B : Type} [NormedCommRing A] [NormedCommRing B] (f : A →+* B) (x : A)

/-- Outgoing Koszul arrow. -/
def release : A × B →+ B where
  toFun z := f z.1 + f x * z.2
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_add_add_comm]

/-- Incoming arrow. -/
def hold : A →+ A × B where
  toFun z := (x * z, -f z)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_comm]

lemma release_apply (z) : release f x z = f z.1 + f x * z.2 := rfl
lemma hold_apply (a) : hold f x a = (x * a, -f a) := rfl

lemma release_hold (a) : release f x (hold f x a) = 0 := by simp [release_apply, hold_apply]

structure Link (C : ℝ) : Prop where
  unit : ‖x‖ ≤ 1
  norm : ∀ a, ‖f a‖ ≤ ‖a‖
  cost : 1 ≤ C
  solve : ∀ b, ∃ z, ‖z‖ ≤ C*‖b‖ ∧ release f x z = b
  exact : ∀ z, release f x z = 0 → ∃ a, ‖a‖ ≤ C*‖z‖ ∧ hold f x a = z

namespace Link

variable {f x} {y : A} {C D : ℝ}

lemma reflect (h : Link f x C) (a) (d : f x ∣ f a) : x ∣ a := by
  obtain ⟨b, e⟩ := d
  obtain ⟨a', _, g⟩ := h.exact (a, -b) (by simp [release_apply, e])
  exact ⟨a', (congrArg Prod.fst g).symm⟩

lemma lift (h : Link f x C) (b) : ∃ a, ‖a‖ ≤ C*‖b‖ ∧ f x ∣ b - f a := by
  obtain ⟨z, g, rfl⟩ := h.solve b
  exact ⟨z.1, (le_max_left ..).trans g, z.2, add_sub_cancel_left ..⟩

lemma nonneg (h : Link f x C) : 0 ≤ C := zero_le_one.trans h.cost

lemma one [NormOneClass A] (hf : ∀ a, ‖f a‖ ≤ ‖a‖) : Link f 1 1 where
  unit := by simp
  norm := hf
  cost := le_rfl
  solve b := ⟨(0, b), by simp [Prod.norm_def], by simp [release_apply]⟩
  exact := by
    rintro ⟨a, b⟩ h
    simp only [release_apply, map_one, one_mul] at h
    exact ⟨a, by simp [Prod.norm_def], by simp [hold_apply, neg_eq_of_add_eq_zero_right h]⟩

variable [IsUltrametricDist A]

lemma mul (h : Link f x C) (g : Link f y D) : Link f (x * y) (D * C) where
  unit := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) h.unit).trans g.unit)
  norm := h.norm
  cost := one_le_mul_of_one_le_of_one_le g.cost h.cost
  solve b := by
    obtain ⟨⟨a, u⟩, m, e⟩ := h.solve b
    obtain ⟨⟨c, v⟩, n, t⟩ := g.solve u
    simp only [release_apply, Prod.norm_def, max_le_iff] at m n e t
    refine ⟨(a + x * c, v), ?_, ?_⟩
    · rw [mul_assoc]
      have du := mul_le_mul_of_nonneg_left m.2 g.nonneg
      exact max_le ((norm_add_le_max ..).trans (max_le (m.1.trans
        (le_mul_of_one_le_left ((norm_nonneg _).trans m.1) g.cost))
        ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) h.unit).trans
          (n.1.trans du))))) (n.2.trans du)
    · rw [←e, ←t]
      simp only [release_apply, map_add, map_mul]
      ring
  exact := by
    rintro ⟨a, b⟩ e
    obtain ⟨c, m, ec⟩ := h.exact (a, f y * b) (by simpa [release_apply, mul_assoc] using e)
    simp only [hold_apply, Prod.mk.injEq] at ec
    obtain ⟨d, n, ed⟩ := g.exact (c, b) (by simp [release_apply, ←ec.2])
    simp only [hold_apply, Prod.mk.injEq] at ed
    refine ⟨d, ?_, by simp [hold_apply, mul_assoc, ed.1, ec.1, ed.2]⟩
    have l : ‖(a, f y * b)‖ ≤ ‖(a, b)‖ :=
      max_le_max le_rfl ((norm_mul_le ..).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((g.norm _).trans g.unit)))
    rw [mul_assoc]
    exact n.trans (mul_le_mul_of_nonneg_left (max_le
      (m.trans (mul_le_mul_of_nonneg_left l h.nonneg))
      ((le_max_right ..).trans (le_mul_of_one_le_left (norm_nonneg (a, b)) h.cost))) g.nonneg)

lemma pow [NormOneClass A] (h : Link f x C) (k : ℕ) : Link f (x ^ k) (C ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact one h.norm
  | succ k ih => rw [pow_succ, pow_succ']; exact ih.mul h

variable [IsUltrametricDist B] [CompleteSpace A] [CompleteSpace B]

lemma near (h : Link f x C) (s : C*‖x - y‖ < 1) : Link f y C := by
  let : IsUltrametricDist (A×B) :=
    ⟨fun i j k => (max_le_max (IsUltrametricDist.dist_triangle_max i.1 j.1 k.1)
      (IsUltrametricDist.dist_triangle_max i.2 j.2 k.2)).trans_eq (max_max_max_comm ..)⟩
  have hf : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K:=1) ?_).continuous
    intro a b
    simpa [dist_eq_norm, ←map_sub] using h.norm (a - b)
  have q0 := mul_nonneg h.nonneg (norm_nonneg (x - y))
  have out (z) : ‖release f x z - release f y z‖ ≤ ‖x - y‖*‖z‖ := by
    rw [release_apply, release_apply, add_sub_add_left_eq_sub, ←sub_mul, ←map_sub]
    exact (norm_mul_le ..).trans (mul_le_mul (h.norm _) (le_max_right ..)
      (norm_nonneg _) (norm_nonneg _))
  have inc (a) : ‖hold f x a - hold f y a‖ ≤ ‖x - y‖*‖a‖ := by
    simp [hold_apply, Prod.norm_def, ←sub_mul]
    exact norm_mul_le ..
  refine ⟨?_, h.norm, h.cost, ?_, ?_⟩
  · have t := (le_mul_of_one_le_left (norm_nonneg (x - y)) h.cost).trans s.le
    simpa using (norm_add_le_max (-(x - y)) x).trans (max_le (by simpa only [norm_neg] using t) h.unit)
  · intro b
    apply correction _ _ h.nonneg q0 s
    · intro z
      obtain ⟨w, m, e⟩ := h.solve (b - release f y z)
      refine ⟨w, m, ?_⟩
      nth_rw 1 [←e]
      exact (out w).trans ((mul_le_mul_of_nonneg_left m (norm_nonneg _)).trans
        (le_of_eq (by ring)))
    · exact show Continuous (fun z : A×B => f z.1 + f y * z.2) from
        (hf.comp continuous_fst).add (continuous_const.mul continuous_snd)
  · intro z e
    apply correction _ _ h.nonneg q0 s
    · intro a
      let i := z - hold f y a
      have ei : release f y i = 0 := by simp [i, e, release_hold]
      obtain ⟨w, m, g⟩ := h.solve (release f x i)
      have g' := out i
      rw [ei, sub_zero] at g'
      have n : ‖w‖ ≤ C*‖x - y‖*‖i‖ := by
        rw [mul_assoc]; exact m.trans (mul_le_mul_of_nonneg_left g' h.nonneg)
      obtain ⟨b, k, hb⟩ := h.exact (i - w) (by rw [map_sub, g, sub_self])
      have bi : ‖b‖ ≤ C*‖i‖ := by
        refine k.trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
        rw [sub_eq_add_neg]
        refine (norm_add_le_max ..).trans (max_le le_rfl ?_)
        rw [norm_neg]
        exact n.trans (mul_le_of_le_one_left (norm_nonneg _) s.le)
      refine ⟨b, bi, ?_⟩
      change ‖i - hold f y b‖ ≤ C*‖x - y‖*‖i‖
      rw [show i - hold f y b = w + (hold f x b - hold f y b) by
        rw [hb, ←add_sub_assoc, add_sub_cancel]]
      exact (norm_add_le_max ..).trans (max_le n ((inc b).trans
        ((mul_le_mul_of_nonneg_left bi (norm_nonneg _)).trans
          (le_of_eq (by ring)))))
    · exact (continuous_const.mul continuous_id).prodMk hf.neg

end Link

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc
