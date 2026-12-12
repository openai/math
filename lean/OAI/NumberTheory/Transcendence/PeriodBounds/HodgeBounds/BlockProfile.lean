module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Narrow
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RankExhaustion
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.SquaredDistance

/-!
# Block profile ABI

Here sorted as low, high. Macroscopic arithmetic in the LimitStates object system.
Volume `h` agrees with both normalized length and cold-anchor squared
distance; `l` with hot-anchor squared distance.
For a state on real wires, take `l`, `h` from log-cardinalities (on **all**
real wires, not just one) of the low and high parts.

Use a product-equality formulation rather than dividing by the (positive) signal amplitude.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open LimitStates _root_.Topology Filter Arena

variable [Digit] [Facts] {ι : Type} {B : Batch ι} {X : ι → Type} [∀ i, Alphabet (X i)]
  [∀ i, AddCommGroup (X i)]

local notation "η" => algebraMap ℝ (Ht B.U)

structure ProfileInterval (t : Therm) (y : Obj B X) (l h : ℝ) : Prop where
  mass : B.mass X = η (l+h)
  band : Obj.Band t.l t.u y
  length : y.length - (Obj.anchor B X t.l).length = η (t.width * h)
  cold : y.sq (Obj.anchor B X t.l) = η (t.width ^ 2 * h)
  hot : y.sq (Obj.anchor B X t.u) = η (t.width ^ 2 * l)

namespace ProfileInterval

variable {t : Therm} {l h : ℝ} {y : Obj B X}

theorem eq_cold (r : ProfileInterval t y l h) (z : h = 0) : y = Obj.anchor B X t.l := by
  refine (Obj.eq_of_length_le r.band.lower ?_).symm
  rw [← sub_nonpos, r.length, z, mul_zero, map_zero]

theorem eq_hot (r : ProfileInterval t y l h) (z : l = 0) : y = Obj.anchor B X t.u := by
  apply Obj.eq_of_length_le r.band.upper
  have a := r.length
  rw [Obj.length_anchor, r.mass, z, zero_add,
    Therm.width, sub_mul, map_sub, map_mul, map_mul] at a
  rw [Obj.length_anchor, r.mass, z, zero_add]
  exact le_of_eq (sub_left_injective a.symm)

end ProfileInterval

omit [Digit] [Facts] in
private theorem limit_close (S : Scale ι)
    {f g a : ι → ℝ}
    (ha : ∀ᶠ i in S.U, S.weight i * a i = 1)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ ε, 0 < ε → ∀ᶠ i in S.U, |f i - g i| ≤ C * (ε * a i)) :
    S.eval f = S.eval g := by
  rw [← sub_eq_zero, ← Scale.eval_sub, Scale.eval_eq_zero_iff, Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (C+1)
  have d0 : 0 < δ := by unfold δ; positivity
  filter_upwards [ha, h δ d0] with i w u
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (S.nonneg i)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left u (S.nonneg i)
    _ = C * δ * (S.weight i * a i) := by ring
    _ < (C+1) * δ := by rw [w,mul_one]; gcongr; exact lt_add_one _
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Passage to the object conclusion. -/
theorem rating_of_payout {t : Therm} {a : ι → ℝ}
    (ha : ∀ᶠ i in B.U, B.weight i * a i = 1)
    {x : Raw B X} {y : Obj B X} (hx : x.Shows y)
    {v : ι → ℝ} {l h : ℝ}
    (hv : B.eval v = η h)
    (hm : B.mass X = η (l+h))
    (hp : ∀ ε, 0 < ε → ∀ᶠ i in B.U, Payout t (x i) (v i) (ε * a i)) :
    ProfileInterval t y l h where
  mass := hm
  band := hx.band ((hp 1 zero_lt_one).mono fun _ p => p.caps)
  length := by
    rw [← hx.length_eq, ← (Raw.shows_anchor B X t.l).length_eq,
      Raw.length, Raw.length, ← Scale.eval_sub, map_mul, ← hv, ← Scale.eval_const_mul]
    apply limit_close _ ha _ t.width_nonneg
    intro ε he
    filter_upwards [hp ε he] with i p
    rw [Raw.anchor, Arena.length_anchor]
    exact p.length
  cold := by
    rw [← hx.sq_eq (Raw.shows_anchor B X t.l),
      Raw.sq, map_mul, ← hv, ← Scale.eval_const_mul]
    exact limit_close _ ha _ (sq_nonneg _) (fun ε he => (hp ε he).mono (fun _ p => p.cold))
  hot := by
    rw [← hx.sq_eq (Raw.shows_anchor B X t.u),
      Raw.sq, map_mul, show η l = η l + η h - η h by abel, ← map_add, ← hm,
      Batch.mass, ← hv, ← Scale.eval_sub, ← Scale.eval_const_mul]
    exact limit_close _ ha _ (sq_nonneg _) (fun ε he => (hp ε he).mono (fun _ p => p.hot))

/-- The scored object on two volumes.
Typically there is a chart on X with parts L and H; the distances
of its two-level step to anchors are given *exactly*, scale-by-scale,
by these log-sizes with temperature factors. -/
structure Scored (t : Therm) (y : Obj B X) (L H : ι → Type)
    : Prop extends ProfileInterval t y (B.span L) (B.span H) where
  low : B.Narrow L
  high : B.Narrow H

theorem scored_of_payout {t : Therm} {a : ι → ℝ}
    (ha : ∀ᶠ i in B.U, B.weight i * a i = 1)
    {x : Raw B X} {y : Obj B X} (hx : x.Shows y) [B.Narrow X]
    {L H : ι → Type} [∀ i, Alphabet (L i)] [∀ i, Alphabet (H i)]
    (e : ∀ i, X i ≃ L i × H i)
    (hp : ∀ ε, 0 < ε → ∀ᶠ i in B.U, Payout t (x i) (width (H i)) (ε * a i)) :
    Scored t y L H := by
  have low : B.Narrow L :=
    B.narrow_of_width_le (Y := X) (.of_forall fun i => by
      rw [width_congr (e i), width_prod]; exact le_add_of_nonneg_right (width_nonneg _))
  have high : B.Narrow H :=
    B.narrow_of_width_le (Y := X) (.of_forall fun i => by
      rw [width_congr (e i), width_prod]; exact le_add_of_nonneg_left (width_nonneg _))
  exact ⟨rating_of_payout ha hx
    (B.eval_tendsto_iff.mpr (B.tendsto_span H))
    (by
      rw [← Scale.span_prod, ← B.span_equiv e]
      exact B.eval_tendsto_iff.mpr (B.tendsto_span X))
    hp, low, high⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
