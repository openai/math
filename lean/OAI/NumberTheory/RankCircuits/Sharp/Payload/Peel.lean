module

public import OAI.NumberTheory.RankCircuits.Sharp.Half

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]

structure Chips where
  C : Type
  [finite : Fintype C]
  bucket : ℝ → ℂ → C
  close {w x y} (hx : ‖x‖ ≤ exp w) (hy : ‖y‖ ≤ exp w)
    (e : bucket w x = bucket w y) : ‖x-y‖ ≤ exp (w-1)

attribute [instance] Chips.finite

lemma has_chips : Nonempty Chips := by
  classical
  obtain ⟨s, -, hs, hall⟩ := (isCompact_closedBall (0 : ℂ) 1).finite_cover_balls
    (show 0 < exp (-1)/2 by positivity)
  simp only [Set.subset_def, Metric.mem_closedBall, dist_zero_right,
    Set.mem_iUnion, exists_prop, Metric.mem_ball] at hall
  obtain ⟨c₀, hc₀, -⟩ := hall 0 (by simp)
  have h (w : ℝ) (x : ℂ) :
      ∃ c : s, ‖x‖ ≤ exp w → dist ((exp w)⁻¹ • x) c < exp (-1)/2 := by
    by_cases hx : ‖x‖ ≤ exp w
    · obtain ⟨c, h, h'⟩ := hall ((exp w)⁻¹ • x) (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (exp_pos _), mul_one]
        exact hx)
      exact ⟨⟨c, h⟩, fun _ => h'⟩
    · exact ⟨⟨c₀, hc₀⟩, fun h => False.elim (hx h)⟩
  choose f hf using h
  let := hs.fintype
  refine ⟨⟨s, f, ?_⟩⟩
  intro w x y hx hy e
  rw [sub_eq_add_neg w, exp_add, ← inv_mul_le_iff₀ (exp_pos _)]
  have hh := dist_triangle_right ((exp w)⁻¹ • x) ((exp w)⁻¹ • y) (f w y)
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at hh
  apply hh.trans
  have := hf w x hx
  rw [e] at this
  exact (add_le_add this.le (hf w y hy).le).trans_eq (add_halves _)

def chips := has_chips.some

def Chip (z : Zoom K) := Bool × Bool × ({σ : Arch K // z.active σ} → chips.C)

noncomputable instance [NumberField K] (z : Zoom K) : Fintype (Chip z) := by unfold Chip; exact Fintype.ofFinite _

lemma focus_count [NumberField K] (σ : Arch K) :
    Fintype.card (Chip (.focus σ)) = 4 * Fintype.card chips.C := by
  classical
  rw [← Nat.card_eq_fintype_card]
  simp [Chip, Zoom.active, Nat.card_eq_fintype_card]
  ring

lemma zoom_sub {z : Zoom K} {x y : K}
    (hx : z.integral x) (hy : z.integral y) : z.integral (x-y) := by
  cases z with
  | focus => exact Half.sub hx hy
  | wide =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x'-y', rfl⟩

lemma zoom_zero (z : Zoom K) (w : ℝ) : z.Bound w 0 := by
  constructor
  · cases z
    · exact ⟨0, rfl⟩
    · exact Half.zero
  · intros
    rw [map_zero, norm_zero]
    exact (exp_pos _).le

lemma peel_one (z : Zoom K) (w : ℝ) (p : K) :
    ∃ (tag : K → Chip z) (c : Chip z → K),
      (∀ i, z.Bound w (c i)) ∧
      ∀ x, z.Bound w x →
        z.Bound (w-1) (x - c (tag x)) ∧
        (x = 0 ∨ x = p → x - c (tag x) = 0) := by
  classical
  let tag : K → Chip z := fun x =>
    (decide (x = 0), decide (x = p), fun σ => chips.bucket w (σ.1 x))
  have h i : ∃ y, z.Bound w y ∧ ((∃ x, z.Bound w x ∧ tag x = i) → tag y = i) := by
    by_cases h : ∃ x, z.Bound w x ∧ tag x = i
    · obtain ⟨x,bx,tx⟩ := h
      exact ⟨x, bx, fun _ => tx⟩
    · exact ⟨0, zoom_zero .., fun a => False.elim (h a)⟩
  choose c hc ht using h
  refine ⟨tag, c, hc, ?_⟩
  intro x hx
  let y := c (tag x)
  have hy : z.Bound w y := hc _
  have e : tag x = tag y := (ht _ ⟨x, hx, rfl⟩).symm
  simp only [tag, Chip, Prod.mk.injEq, decide_eq_decide] at e
  refine ⟨⟨zoom_sub hx.integral hy.integral, fun σ hσ => ?_⟩, ?_⟩
  · rw [map_sub]
    exact chips.close (hx.norm σ hσ) (hy.norm σ hσ) (congrFun e.2.2 ⟨σ,hσ⟩)
  · rw [sub_eq_zero]
    rintro (h|h)
    · exact h.trans (e.1.mp h).symm
    · exact h.trans (e.2.1.mp h).symm

structure Strip (z : Zoom K) (n : ℕ) (w : ℝ) where
  c : Fin n → Chip z → K
  tag : Fin n → K → Chip z
  size i j : z.Bound (w-i.val) (c i j)

namespace Strip

variable {z : Zoom K} {w : ℝ} {n : ℕ}

def error (s : Strip z n w) (x : K) : K :=
  x - ∑ i, s.c i (s.tag i x)

lemma peel (z : Zoom K) (w : ℝ) (p : Fin n → K) :
    ∃ s : Strip z n w, ∀ x, z.Bound w x →
      z.Bound (w-n) (s.error x) ∧ (∀ i, x = p i → s.error x = 0) := by
  induction n with
  | zero =>
    let s : Strip z 0 w := ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
    exact ⟨s, fun x hx => ⟨by simpa [error], fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih (fun i => p i.castSucc)
    obtain ⟨t,c,hc,ht⟩ := peel_one z (w-n) (s.error (p (Fin.last n)))
    let s' : Strip z (n+1) w :=
      { c := Fin.lastCases c s.c
        tag := Fin.lastCases (t ∘ s.error) s.tag
        size := by
          intro i j
          induction i using Fin.lastCases
          · simpa using hc j
          · simpa using s.size _ j }
    refine ⟨s', fun x hx => ?_⟩
    have : s'.error x = s.error x - c (t (s.error x)) := by
      rw [error, Fin.sum_univ_castSucc, ← sub_sub]
      simp [s', error]
    rw [this, Nat.cast_succ, ← sub_sub]
    obtain ⟨b,e⟩ := hs x hx
    obtain ⟨b',e'⟩ := ht _ b
    refine ⟨b', fun i => ?_⟩
    induction i using Fin.lastCases
    · exact fun h => e' (.inr (congrArg _ h))
    · exact fun h => e' (.inl (e _ h))

open scoped Classical in
def bit (s : Strip z n w) (i : Fin n) (j : Chip z) (x : K) : ℤ :=
  if j = s.tag i x then 1 else 0

lemma bits (s : Strip z n w) (i j x) : s.bit i j x = 0 ∨ s.bit i j x = 1 := by
  unfold bit
  split <;> simp

lemma repr [NumberField K] (s : Strip z n w) {x : K} (h : s.error x = 0) :
    ∑ i, ∑ j, s.c i j * s.bit i j x = x := by
  classical
  rw [error, sub_eq_zero] at h
  simpa [bit] using h.symm

end Strip

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
