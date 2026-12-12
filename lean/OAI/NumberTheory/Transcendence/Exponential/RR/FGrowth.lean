module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FHeight

/-!
# Growth along relatively short paths

Tracking word-length dependence explicitly (variant of
`Cover.directHol_growth`, by the same proof). On continuing to
many edges we should NOT pay the full exponent per edge—the
products split the word.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker
open Kernel Filter

variable {k : Type} [Field k] {l : Line k} {A : Cover l} {α : Type}

/-- Bound defining our edge exponent. -/
def CoreGrowth (ω : α → Ω[A⁄k]) (σ : k →+* ℂ) (c : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∀ p : A.Pt σ, InCore (2 * exp t) (A.proj σ p) →
    ∀ i, ‖p (A.ω.symm (ω i))‖ ≤ exp (c*t)

lemma eventual_coreGrowth [Finite α] (ω : α → Ω[A⁄k]) (σ : k →+* ℂ) :
    ∀ᶠ c in atTop, CoreGrowth ω σ c := by
  choose n h using fun i => A.exists_core_growth σ (A.ω.symm (ω i))
  filter_upwards [eventually_all.mpr (fun i => eventually_ge_atTop (n i : ℝ))]
    with c hc t ht p hp i
  refine (h i (exp t) (by linarith [Real.add_one_le_exp t]) p hp).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hc i) (by linarith))

variable {ω : α → Ω[A⁄k]} {σ : k →+* ℂ} {x y : U (l.poles σ)}
  {r n : ℕ} {c t : ℝ}

namespace CoreGrowth
variable (h : CoreGrowth ω σ c)
include h

lemma directHol (ht : 1 ≤ t) (e : Edge (exp t) x y) (u : A.Fiber σ x)
    (w : List α) (hw : w.length ≤ r)
    (z : ℂ) (hz : z ∈ segment ℝ (x:ℂ) y) :
    ‖A.directHol ω r x u z w‖ ≤ exp (w.length * ((c+2) * t)) := by
  induction w generalizing z with
  | nil => simp [Cover.directHol_nil]
  | cons i w ih =>
    set J := segment ℝ (x:ℂ) y
    have hx : (x:ℂ) ∈ J := left_mem_segment ..
    have cv : Convex ℝ J := convex_segment ..
    have b (s : ℂ) (hs : s ∈ J) :
        InCore (2 * exp t) (A.proj σ (A.directSection x u s)) := by
      apply e.segment_core
      change A.z _ ∈ _
      rwa [A.z_directSection u (e.segment_subset hs)]
    have d : ‖z - x.val‖ ≤ exp (t+t) := by
      refine (norm_sub_le_of_mem_segment hz).trans ((norm_sub_le ..).trans ?_)
      rw [Real.exp_add]
      nlinarith [e.source.norm_le, e.target.norm_le, Real.add_one_le_exp t]
    rw [← sub_zero (A.directHol ω r x u z _),
      ← show A.directHol ω r x u x (i::w) = 0 by simp [Cover.directHol_self]]
    rw [List.length_cons, Nat.cast_add_one, show (_+1)*_ =
      (c*t + w.length*((c+2)*t)) + (t+t) by ring, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left d (Real.exp_nonneg _))
    refine cv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => A.directHol ω r x u s (i::w))
      (fun s hs => (A.directHol_deriv ω r x u
        ((cv.segment_subset hx hs).trans e.segment_subset) i hw).hasDerivWithinAt) ?_ hx hz
    intro s hs
    rw [norm_mul, Real.exp_add]
    exact mul_le_mul (h t ht _ (b s hs) i) (ih (le_of_lt hw) s hs)
      (norm_nonneg _) (Real.exp_nonneg _)

lemma lifted_edge (ht : 1 ≤ t) (e : Edge (exp t) x y) (u : A.Fiber σ x)
    (w : List α) (hw : w.length ≤ r) :
    ‖regularHolonomy ω (.fin r) (A.lift (direct x y) u) w‖ ≤
      exp (w.length * ((c+2) * t)) := by
  have b := h.directHol ht e u w hw y (right_mem_segment ..)
  rwa [Cover.directHol, toU_coe] at b

lemma lifted_short (ht : 1 ≤ t) {q : πpath x y}
    (hq : Short (exp t) n q) (u : A.Fiber σ x) (w : List α) (hw : w.length ≤ r) :
    ‖regularHolonomy ω (.fin r) (A.lift q u) w‖ ≤
      exp (w.length * ((c+2) * t + n)) := by
  induction hq generalizing w with
  | refl =>
    rw [A.lift_refl, regularHolonomy_cast, regularHolonomy, holonomy_refl]
    cases w
    · simp
    · simp; positivity
  | @step m y z p hp e ih =>
    rw [A.lift_trans, regularHolonomy_cast, regularHolonomy, holonomy_trans,
      Series.mul_apply _ _ (show (Bound.fin r).Allows w.length from hw)]
    rw [Nat.cast_add_one, ← add_assoc, add_comm _ (1:ℝ), mul_add, mul_one, Real.exp_add]
    refine (norm_sum_le_of_le (n := fun _ => exp (w.length * ((c+2)*t+m))) _ ?_).trans ?_
    · intro s hs
      have hl := Series.split_lengths hs
      rw [norm_mul, ← hl, Nat.cast_add, add_mul, Real.exp_add]
      exact mul_le_mul ((h.lifted_edge ht e _ _ (by omega)).trans (by gcongr; simp))
        (ih _ (by omega)) (by positivity) (by positivity)
    · rw [Finset.sum_const, Series.card_splits, nsmul_eq_mul, Nat.cast_add_one]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)

lemma short (hc : 0 ≤ c) (ht : 1 ≤ t)
    {u v : A.Pt σ} (p : πpath u v)
    (hp : Short (exp t) n (p.map (A.projC σ))) (w : Word α r) :
    ‖regularHolonomy ω (.fin r) p w‖ ≤ exp (r * ((c+2) * t + n)) := by
  have b := h.lifted_short ht hp ⟨u,rfl⟩ w w.length_le
  rw [A.lift_unique _ _ ⟨v,rfl⟩ p (by simp), regularHolonomy_cast] at b
  refine b.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w.length_le) ?_))
  have : 0 ≤ t := by linarith
  positivity

end CoreGrowth

namespace Paths

variable {a : Point k A} {g : Tests a} {p : Paths g σ}

/-- Fixed analytic geometry costs fit in h. -/
structure Ready (p : Paths g σ) (ω : α → Ω[A⁄k]) (h : ℝ) : Prop where
  core : CoreGrowth ω σ h
  path u : Short (exp h) ⌈h⌉₊ ((p.path u).map (A.projC σ))
  twist : K.twist l ≤ h

lemma eventual_ready [Finite α] (p : Paths g σ) (ω : α → Ω[A⁄k]) :
    ∀ᶠ h in atTop, p.Ready ω h := by
  filter_upwards [eventual_coreGrowth ω σ, eventually_all.mpr
    (fun u => eventually_short ((p.path u).map (A.projC σ))),
    eventually_ge_atTop (K.twist l : ℝ), eventually_gt_atTop (0:ℝ)]
    with h hc hp ht h0
  exact ⟨hc, fun u => (hp u).mono_radius h0 (by linarith [Real.add_one_le_exp h]), ht⟩

namespace Ready

variable {h B P : ℝ} (s : p.Ready ω h)
include s

lemma shortRoute (hh : 0 ≤ h) (ht : 0 ≤ t)
    {q : πpath (center a σ) y} (hq : Short (exp t) n q) (u : Block a σ) :
    Short (exp (h+t)) (⌈h⌉₊ + n) ((p.route q u).symm.map (A.projC σ)) := by
  rw [πpath.map_symm, route, πpath.map_trans, Cover.proj_lift]
  exact (((s.path u).mono_radius (by positivity) (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right ht))).trans
      ((hq.mono_radius (by positivity) (Real.exp_le_exp.mpr (le_add_of_nonneg_left hh))).cast ..)).symm

variable [NumberField k] [Fintype α]
  {D I : Type} [Finite D] [Nonempty D] [Fintype I] [DecidableEq I]
  {M : α → Matrix I I k}

lemma par (e : Regime k α B h P) (u : Allowed D M r h) (ht : 0 ≤ t)
    {q : πpath (center a σ) y} (hq : Short (exp t) n q) (x : Block a σ) (i j) :
    ‖parallel ω M (p.route q x).symm i j‖ ≤
      exp (h * ((h+2)*(h+t) + (h+1 + n)) + h * (h^2 + 2*h)) := by
  have hh := e.one
  let v : Emb ℂ := ⟨none,.id _⟩
  have hs := u.letterSize e.degree e.alphabet (v.comap σ)
  rw [u.stops.parallel_eq, Stops.subst_apply, Matrix.sum_apply]
  refine (hs.stencil (r := r)
    (u := fun w => regularHolonomy ω (.fin r) (p.route q x).symm w)
    (s.core.short e.nonneg (show 1 ≤ h+t by linarith) _ (s.shortRoute e.nonneg ht hq x)) i j).trans ?_
  rw [show v.arch (2*h) = 2*h from rfl, Nat.cast_add]
  have := e.nonneg
  have hr := u.depth
  have hc := (Nat.ceil_lt_add_one e.nonneg).le
  gcongr

omit s in
private lemma fit (e : Regime k α B h P) (ht : 0 ≤ t) (n : ℕ) :
    B + h*t + (h * ((h+2)*(h+t) + (h+1 + n)) + h * (h^2 + 2*h)) ≤
      P + Real.sqrt (√P) * (t + n) := by
  refine le_trans (add_le_add (add_le_add e.upper le_rfl) le_rfl) ?_
  refine le_trans ?_ (add_le_add e.fourth (mul_le_mul_of_nonneg_right e.precision (by positivity)))
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le e.large
  rw [← sub_nonneg]; ring_nf; positivity

variable [Algebra k qbar] {T : Tower A} {a₀ a₁ : k}

lemma growth (e : Regime k α B h P) (u : Allowed D M r h)
    (i : D ≃ Sheet T.Y a) (w : K.Packet T.Z a₀ a₁ B) (v : Sol σ qbar) :
    p.Growth ω M i w v P := by
  intro t ht n y q hq j k
  rw [value, of_apply, kroneckerMap_apply, norm_mul]
  refine le_trans ?_ (Real.exp_le_exp.mpr (fit e ht n))
  rw [Real.exp_add]
  refine mul_le_mul ?_ (s.par e u ht hq ..) (norm_nonneg _) (by positivity)
  let z := p.endpoint i v q j.2 j.1.1
  refine ((w.left k.1).growth σ z.val).trans ?_
  rw [z.property, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (max_le (Real.one_le_exp ht)
    hq.target.norm_le) _).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right s.twist ht)

end Ready
end Paths

end OAI.NumberTheory.Transcendence.Exponential.RR.F
