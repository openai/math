module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShortTrails
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RankTwoBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Resolution
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Envelope
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Chop

/-!
# Recovery from a short shortStepChain

Rank-two and H-norm share the `ShortRecovery` lemma type.
We show how `RankTwoBound` follows, with sprints supplied by the deck construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open Arena Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [Digit]

def dim (I : Type) (K : Region) (c : ℤ) (hot : Bool) : ℝ :=
  width (I → Word (cond hot (K.low c) (K.high c)))

def ShortRecovery (thermal : Arena → ℝ → Prop) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (t : Therm) (L N : ℕ) (R D : ℝ),
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
  ∀ᶠ k in Filter.atTop,
    ∀ {A : Arena}, thermal A k →
    ∀ {X : Type} [Alphabet X] [AddCommGroup X], width X ≤ R * Real.log k →
    ∀ (hot : Bool) (K : Region) (m : X ≃ (I → Word K) × Unit) (e : X ≃ (I → Word K))
      (c : ℤ)
      (π : Equiv.Perm (X × X)),
      AnnularComparison.Made hot K m e π N → AnnularComparison.Made hot K m e π⁻¹ N →
    ∀ (y x : A X), Caps t.l t.u y → Caps t.l t.u x →
      BoundedStepChain t k D δ L (y ⊠ x) (y ⊠ x) π →
      (∀ G : Glow A, dist (debut G t 0 x) (G.bilevel (e.trans (K.chop I c)) 0 t.width)
        ≤ δ * √(Real.log k)) →
      t.width * √(dim I K c hot) ≤ dist y (A.anchor X (extreme t hot)) + ε * √(Real.log k)

variable {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X] {t : Therm}
    {I : Type} [Finite I]

def brim (K : Region) (hot : Bool) : ℤ := cond hot K.hi K.lo

omit [Alphabet X] [AddCommGroup X] [Finite I] in
lemma brim_dim (K : Region) (hot : Bool) (e : X ≃ (I → Word K)) :
    dim I K (brim K hot) hot = width X := by
  rw [dim,width_congr e]
  cases hot
  · exact congrArg (fun r => width (I → Word r)) (K.high_of_le le_rfl)
  · exact congrArg (fun r => width (I → Word r)) (K.low_of_ge le_rfl)

lemma brim_other (K : Region) (hot : Bool) :
    dim I K (brim K hot) (!hot) = 0 := by
  rw [dim, Region.width_columns]
  cases hot
  · have : (K.low K.lo).len = 0 := Region.len_zero _ |>.mpr (by simp)
    simp [brim,this]
  · have : (K.high K.hi).len = 0 := Region.len_zero _ |>.mpr (by simp [K.le])
    simp [brim,this]

def edge (t : Therm) (hot : Bool) := cond hot t.width 0

omit [Digit] in
lemma edge_nonneg (t : Therm) (hot : Bool) : 0 ≤ edge t hot := by
  cases hot
  · exact le_rfl
  · exact t.width_nonneg

lemma debut_extreme (G : Glow A) (hot : Bool) :
    debut G t 0 (A.anchor X (extreme t hot)) = G.tile X (edge t hot) := by
  cases hot
  · exact debut_lower G le_rfl
  · rw [edge, Bool.cond_true, ← zero_add t.width]
    exact debut_upper G le_rfl

variable [Facts]

omit [AddCommGroup X] in
lemma edge_dim (G : Glow A) (hot : Bool) (K : Region) (e : X ≃ (I → Word K)) (c : ℤ) :
    dist (G.bilevel (e.trans (K.chop I c)) 0 t.width) (G.tile X (edge t hot))
      = t.width * √(dim I K c hot) := by
  have := t.width_nonneg
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ dim I K c hot from width_nonneg _),
    bilevel_score G _ le_rfl this (edge_nonneg ..)]
  cases hot <;> simp [edge, dim]

lemma brim_eq (G : Glow A) (hot : Bool) (K : Region) (e : X ≃ (I → Word K)) :
    G.bilevel (e.trans (K.chop I (brim K hot))) 0 t.width =
      debut G t 0 (A.anchor X (across t hot)) := by
  rw [show across t hot = extreme t (!hot) by cases hot <;> rfl, debut_extreme]
  apply dist_eq_zero.mp
  rw [edge_dim,brim_other]; simp

lemma caps_extreme (hot : Bool) : Caps t.l t.u (A.anchor X (extreme t hot)) := by
  cases hot
  · exact caps_anchor A le_rfl t.le
  · exact caps_anchor A t.le le_rfl

lemma caps_across (hot : Bool) : Caps t.l t.u (A.anchor X (across t hot)) := by
  cases hot
  · exact caps_extreme true
  · exact caps_extreme false

lemma caps_sq (hot : Bool) {y : A X} (hy : Caps t.l t.u y) :
    dist y (A.anchor X (across t hot)) ^ 2 + dist y (A.anchor X (extreme t hot)) ^ 2 ≤
      (t.width * √(width X)) ^ 2 := by
  have hl := hy.dist_lower
  have hu := hy.dist_upper
  rw [Therm.width,mul_pow,Real.sq_sqrt (width_nonneg _)]
  cases hot <;> simp only [extreme, across, Bool.false_eq_true, ↓reduceIte, Bool.cond_false,
    Bool.cond_true] <;> linear_combination hl + hu

omit [Digit] [Facts] in
private lemma recover {a b c r ε d M : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (he : 0 < ε)
    (hd : 0 ≤ d) (s : c^2 + b^2 ≤ a^2) (h : a ≤ b + d*r)
    (u : a ≤ M*r) (v : 2*M*d ≤ ε^2) :
    c ≤ ε*r := by
  apply le_of_sq_le_sq _ (by positivity)
  linear_combination s + sq_nonneg (a-b) + 2*a*h + 2*d*r*u + r^2*v

theorem ShortRecovery.rankTwoEstimate {thermal} (h : ShortRecovery thermal) : RankTwoBound thermal := by
  intro U p hc ht hp γ w I _ _ t N D ε he
  obtain ⟨d,n,s⟩ := deck_shortStepChain (d := D) hp γ w
  let M := t.width * √D
  have := t.width_nonneg
  have hm : 0 ≤ M := by unfold M; positivity
  let r := ε^2 / (2*(M+1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨δ,hδ,a⟩ := h I t n N D d _ hr
  refine ⟨δ,hδ, ?_⟩
  filter_upwards [eventually_ge_atTop 1, a] with k hk pay
    A ta X _ _ hw f ρ hadd hq hc' lip price K m e hot hi hj y x cy cx split dex
  have loop := s hk (show Oval t k D δ p ρ f from
    ⟨hc,ht,hp,hadd,hq,hc',lip,price⟩)
  rw [split] at loop
  specialize pay ta hw hot K m e (brim K hot) (ρ γ) hi hj y x cy cx loop (fun G => by
    rw [brim_eq, debut_dist G le_rfl cx (caps_across hot)]
    exact dex)
  rw [brim_dim K hot e] at pay
  refine recover (M := M) (by positivity) (by positivity) he hr.le (caps_sq hot cy)
    pay ?_ ?_
  · unfold M
    rw [mul_assoc, ← Real.sqrt_mul' _ (Real.log_nonneg hk)]
    gcongr
  · refine le_trans ?_ (le_of_eq (show 2*(M+1)*r = ε^2 from mul_div_cancel₀ _ (by positivity)))
    gcongr
    exact le_add_of_nonneg_right zero_le_one

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
