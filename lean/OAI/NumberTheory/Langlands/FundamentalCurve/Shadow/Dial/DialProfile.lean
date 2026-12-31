module

public import Mathlib.Data.EReal.Operations

/-!
# Reading depth off two rank paths

The two paths considered are the rate of the graph obstruction
(labelled O), and the normalized window rank (Q).
They determine depth in terms of a pole test for nonpositive
bounds, and a rank test for positive bounds. This common profile
works also for points where only tangent data are used.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial

def Flat (O : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ s, t ≤ s → s * O s = t * O t

structure Profile (O Q : ℝ → ℝ) (d : EReal) : Prop where
  nonneg : 0 ≤ d ↔ O 0 = 0
  pole {t : ℝ} : 0 ≤ t → (-↑t ≤ d ↔ Flat O t)
  pos {t : ℝ} : 0 < t → 0 ≤ d → (t ≤ d ↔ Q t = 0)

variable {O Q O' Q' : ℝ → ℝ} {d d' : EReal}

theorem flat_const (a t : ℝ) : Flat (fun _ => a) t ↔ a = 0 := by
  constructor
  · intro h
    by_contra k
    exact (lt_add_one t).ne' (mul_right_cancel₀ k (h _ (lt_add_one t).le))
  · rintro rfl s _; simp

private theorem change_arg {r : ℝ} (hr : 0 < r) (a : ℝ) (p : ℝ → Prop) :
    (∀ x, r*a ≤ x → p x) ↔ ∀ x, a ≤ x → p (r*x) := by
  refine ⟨fun h x hx => h _ ((mul_le_mul_iff_right₀ hr).mpr hx),fun h x hx => ?_⟩
  obtain ⟨y,rfl⟩ : ∃ y, r*y = x := ⟨_, mul_div_cancel₀ x hr.ne'⟩
  exact h _ ((mul_le_mul_iff_right₀ hr).mp hx)

private theorem flat_scale {r k : ℝ} (hr : 0 < r) (hk : k ≠ 0)
    (ho : ∀ t, O' (r*t) = O t * k) (t) :
    Flat O' (r*t) ↔ Flat O t := by
  unfold Flat
  rw [change_arg hr]
  apply forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [ho,ho,mul_assoc,mul_assoc r,mul_right_inj' hr.ne',← mul_assoc,← mul_assoc,mul_left_inj' hk]

private theorem emult {r : ℝ} (hr : 0 < r) (a : ℝ) (z : EReal) :
    ((r*a : ℝ) : EReal) ≤ r*z ↔ a ≤ z := by
  induction z with
  | bot => rw [EReal.coe_mul_bot_of_pos hr]; simp [-EReal.coe_mul]
  | top => rw [EReal.coe_mul_top_of_pos hr]; simp
  | coe z => rw [← EReal.coe_mul,EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff,mul_le_mul_iff_right₀ hr]

private theorem cmp {x y : EReal} (h : ∀ a : ℝ, a ≤ x → a ≤ y) : x ≤ y := by
  by_contra! k
  obtain ⟨a,l,g⟩ := EReal.exists_between_coe_real k
  exact l.not_ge (h a g.le)

private theorem ext {x y : EReal} (h : ∀ a : ℝ, a ≤ x ↔ a ≤ y) : x = y :=
  le_antisymm (cmp fun a => (h a).mp) (cmp fun a => (h a).mpr)

theorem Profile.positive (p : Profile O Q d) {t : ℝ} (ht : 0 < t) :
    t ≤ d ↔ O 0 = 0 ∧ Q t = 0 := by
  rw [← p.nonneg]
  constructor
  · intro h
    have z := (EReal.coe_nonneg.mpr ht.le).trans h
    exact ⟨z,(p.pos ht z).mp h⟩
  · exact fun h => (p.pos ht h.1).mpr h.2


theorem Profile.scales (p : Profile O Q d) (p' : Profile O' Q' d')
    {r k : ℝ} (hr : 0 < r) (hk : k ≠ 0)
    (ho : ∀ t, O' (r*t) = O t * k) (hq : ∀ t, Q' (r*t) = Q t * k) :
    d' = ↑r * d := by
  apply ext
  intro a
  obtain ⟨t,rfl⟩ : ∃ t, r*t = a := ⟨_,mul_div_cancel₀ a hr.ne'⟩
  rw [emult hr]
  rcases lt_or_ge 0 t with ht|ht
  · have o := ho 0
    rw [mul_zero] at o
    rw [p'.positive (mul_pos hr ht),p.positive ht,o,hq]
    simp [hk]
  · have nn := neg_nonneg.mpr ht
    rw [← neg_neg t,mul_neg,EReal.coe_neg,p'.pole (mul_nonneg hr.le nn),
      EReal.coe_neg,p.pole nn]
    exact flat_scale hr hk ho _

theorem Profile.unique (p : Profile O Q d) (p' : Profile O Q d') : d = d' := by
  simpa using p'.scales p one_pos one_ne_zero (by simp) (by simp)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial
