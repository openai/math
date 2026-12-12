module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SpreadPackets
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ
import OAI.NumberTheory.Transcendence.Shared.HeightScale
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# Coordinate height bounds

See also `BranchHeight` (analogous §5 API, similar code).
For *Arithmetic estimates* H and §10. Backing includes charts with normalized
projective coordinates and additional coordinates by regular expressions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arith OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Asymptotics

variable [Digit] {V : Chapel} {I ι : Type} {u : Ultrafilter ι}

@[expose] public section

/-- Height condition with budget scale `B`. -/
structure MetricVelocity (k : LogScale u) (a : ι → Hour V I) (B : ι → ℝ) : Prop where
  log : (fun n => Real.log (k.height n)) =O[↑u] B
  cost (x : V.A) : (fun n => Arith.height ((a n).b x)) =O[↑u] B

def CoordinateGrowth (k : LogScale u) (a : ι → Hour V I) (α : ℝ) : Prop :=
  MetricVelocity k a (fun n => (k.height n)^α * (a n).leaf.δ)

/-- Regular expressions in some coordinates `g`
(with algebraic constants, addition, multiplication, and inversion of units).
The generation hypothesis will just mean all functions have such expressions. -/
inductive Built {A : Type} [CommRing A] [Algebra ℚ A] {J : Type} (g : J → A) :
    A → Prop where
  | var (j : J) : Built g (g j)
  | const {x} (h : IsAlgebraic ℚ x) : Built g x
  | add {x y} : Built g x → Built g y → Built g (x+y)
  | mul {x y} : Built g x → Built g y → Built g (x*y)
  | inv (v : Aˣ) : Built g (v : A) → Built g (↑(v⁻¹))

end

variable (k : LogScale u) (a : ι → Hour V I) {J : Type}

private lemma built_cost (g : J → V.A) (s : ExpScale ι)
    (h : ∀ j, s.HeightO (fun n => (a n).b (g j))) {x} (hx : Built g x) :
    s.HeightO (fun n => (a n).b x) := by
  induction hx with
  | var j => exact h j
  | add _ _ l r => simpa only [map_add] using l.add r
  | mul _ _ l r => simpa only [map_mul] using l.mul r
  | inv v _ ih => simpa using ih.inv
  | @const x hx =>
    obtain ⟨p,hp,hx⟩ := hx
    obtain ⟨C,hC⟩ := ((p.rootSet_finite qbar).image height).bddAbove
    refine s.isBigO_smaller (s.isBigO_const C) (fun _ => height_nonneg _) fun n =>
      hC ⟨_, Polynomial.mem_rootSet.mpr ⟨hp, ?_⟩, rfl⟩
    change Polynomial.aeval ((a n).b.toRatAlgHom x) p = 0
    rw [Polynomial.aeval_algHom_apply, hx, map_zero]

/-- Suffices to include affine coordinate heights in the budget. -/
public theorem pulse_affine [Finite J] (g : J → V.A) (hg : ∀ x, Built g x)
    {B : ι → ℝ}
    (hb : (fun n =>
      1 + affineHeight (fun j => (a n).b (g j)) + Real.log (k.height n)) =O[↑u] B) :
    MetricVelocity k a B := by
  let z n := 1 + affineHeight (fun j => (a n).b (g j)) + Real.log (k.height n)
  have hl (n) : Real.log (k.height n) ≤ z n :=
    le_add_of_nonneg_left (add_nonneg zero_le_one (affineHeight_nonneg _))
  let s : ExpScale ι := ⟨u,z,tendsto_atTop_mono hl k.log.grows⟩
  have he := k.log.grows.eventually (eventually_ge_atTop 0)
  have hj (j) : s.HeightO (fun n => (a n).b (g j)) := by
    exact s.heightO_iff.mpr ⟨1, one_pos, he.mono fun n hn =>
      (height_le_affineHeight (Set.finite_range (fun j => (a n).b (g j))) j).trans <|
      (le_add_of_nonneg_left zero_le_one).trans <|
      (le_add_of_nonneg_right hn).trans_eq (one_mul _).symm⟩
  refine ⟨IsBigO.trans (.of_bound' (he.mono fun n hn => ?_)) hb,
    fun x => IsBigO.trans (built_cost a g s hj (hg x)) hb⟩
  exact (Real.norm_of_nonneg hn).trans_le ((hl n).trans (le_abs_self _))

public theorem kpulse_of_K1 [Finite J] (g : J → V.A) (hg : ∀ x, Built g x)
    {α : ℝ}
    (hb : ∀ᶠ n in u, 1 + affineHeight (fun j => (a n).b (g j)) + Real.log (k.height n) ≤
      (k.height n)^α * (a n).leaf.δ) :
    CoordinateGrowth k a α := by
  refine pulse_affine k a g hg (.of_bound' ?_)
  filter_upwards [hb, k.grows.eventually (eventually_ge_atTop 1)] with n hn hk
  rw [Real.norm_of_nonneg
    (add_nonneg (add_nonneg zero_le_one (affineHeight_nonneg _)) (Real.log_nonneg hk))]
  exact hn.trans (le_abs_self _)

/-- For charts reporting projective coordinates normalized to have a coordinate 1. -/
public theorem pulse_projective [Finite J] (g : J → V.A) (hg : ∀ x, Built g x)
    (h1 : ∀ᶠ n in u, ∃ j, (a n).b (g j) = 1) :
    MetricVelocity k a (fun n =>
      1 + projectiveHeight (fun j => (a n).b (g j)) + Real.log (k.height n)) := by
  refine pulse_affine k a g hg (.of_bound' ?_)
  filter_upwards [h1] with n hn
  rw [affineHeight_of_one hn]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
