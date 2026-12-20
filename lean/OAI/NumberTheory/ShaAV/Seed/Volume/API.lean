module
public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.AG.CI.Basic
public import OAI.NumberTheory.ShaAV.Twist.AV
public import OAI.NumberTheory.ShaAV.NN.Basic

/-!
# Interface: arithmetic bounds for complete intersections

Consider a transverse intersection of sections on an abelian variety as in
`Sec`. Thus we allow an optional twist and work with sections of the
pullback of O(`l`) under multiplication by `n`, viewed geometrically
as forms of degree `d = n^2 * l`. We assume that in this same degree we
have a full spanning family of small sections, with the same field and
descent action as for the intersection.

We bound

* the sum of heights of intersection points;
* also a field-of-definition cost (in particular, discriminant) per
  intersection point in terms of its height.

For these purposes we don't even require compatibility assumptions between
the action and the multiplier `n`. We need only a few abstract properties
of the action which automatically hold for plain and twisted actions.
-/

@[expose] public section

namespace SAV.Volume

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Real

variable [NNData]

/-- Data obtained from a transverse small complete intersection. -/
structure Report (X : AV) (C : ℝ) {F : Amb} (A : Action F X) (K : Amb) [NumberField K]
    (d l : ℕ) (H : ℝ) (f : Fin X.g → X → ℂ) : Prop where
  finite : (zeros f).Finite
  nonempty : (zeros f).Nonempty
  card : (zeros f).ncard = X.e * d ^ X.g
  orbit {x} : x ∈ zeros f → A.orbit K x ⊆ zeros f
  smooth {x} : x ∈ zeros f → A.Smooth x
  rat {x} : x ∈ zeros f → X.Rat alg x
  height : (∑ x ∈ finite.toFinset, d * X.height x) ≤
    (zeros f).ncard * (C * (H + l + log d))
  cost {x} : x ∈ zeros f → ∀ [NumberField (A.field K x)],
    adelicCost (A.field K x) ≤ C * (adelicCost K + H + d * X.height x + (log d)^2)

/-- Uniform bound, for use with a plain or twisted action. -/
def Bound (X : AV) (C : ℝ) : Prop :=
  ∀ {F : Amb} [NumberField F] (A : Action F X)
    {K : Amb} [NumberField K] (_ : F ≤ K),
    A.Modest → (∀ x, A.Smooth x ↔ X.Rat alg x) →
    ∀ {act : AutC → X → X}, (∀ g : fixer F, act g.val = A.act g) →
    ∀ {n l : ℕ} {H : ℝ} {f : Fin X.g → X → ℂ},
    0 < n → 0 < l → 1 ≤ H →
    X.sec n l ≤ Submodule.span ℂ {p | X.SmallSec n l act K H p} →
    (∀ i, X.SmallSec n l act K H (f i)) →
    X.Transverse (n ^ 2 * l) (fun i => X.geo n l (f i)) →
    Report X C A K (n ^ 2 * l) l H f

/-- Existence of uniform bounds. -/
class Theory : Prop where
  exists_bound (X : AV) [X.Standard] [X.Algebraic] : ∃ C : ℝ, 1 ≤ C ∧ Bound X C

variable {X : AV} {C : ℝ} {F K : Amb} [NumberField F] [NumberField K]
  {n l : ℕ} {H : ℝ} {f : Fin X.g → X → ℂ}

/-- Use on a twist. -/
lemma Bound.twist (b : Bound X C) {d : X.Defined F} (T : Twist (X.auto d))
    (le : F ≤ K) (hn : 0 < n) (hl : 0 < l) (hH : 1 ≤ H)
    (sp : X.sec n l ≤ Submodule.span ℂ {p | X.SmallSec n l T.actAll K H p})
    (hf : ∀ i, X.SmallSec n l T.actAll K H (f i))
    (tr : X.Transverse (n ^ 2 * l) (fun i => X.geo n l (f i))) :
    Report X C T.toAction K (n ^ 2 * l) l H f :=
  b _ le (T.modest (X.auto_modest d)) (fun _ => T.smooth_iff.trans (X.auto_smooth_iff d))
    T.actAll_val hn hl hH sp hf tr

/-- Untwisted case with multiplier one. -/
lemma Bound.plain [X.Standard] (b : Bound X C) (d : X.Defined F)
    (le : F ≤ K) (hl : 0 < l) (hH : 1 ≤ H)
    (sp : X.sec 1 l ≤ Submodule.span ℂ {p | X.SmallSec 1 l X.act K H p})
    (hf : ∀ i, X.SmallSec 1 l X.act K H (f i))
    (tr : X.Transverse l f) :
    Report X C (X.auto d).toAction K l l H f := by
  simpa only [one_pow, one_mul] using b _ le (X.auto_modest d) (fun _ => X.auto_smooth_iff d)
    (act := X.act) (fun _ => rfl) Nat.one_pos hl hH sp hf (by simpa using tr)

end SAV.Volume
