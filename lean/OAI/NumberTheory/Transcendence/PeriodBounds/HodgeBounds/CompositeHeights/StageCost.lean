module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Env
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SpreadPackets

/-!
# Paying for an arithmetic stage

For H (§H6–7), K (§11).
Same API works for *p-adic Schanuel*, other residue base prime.

* Before selecting vertices or paths, a vertical radius `rw` through which
  we will ensure continuation (`Guidance`).
* Choose fixed itinerary vertices (`Sites`), knot depth t.
  Obtain `Rates` (uniform constants).
* Given width cap n choose any finite family of kits (frame
  data; Kit doesn't demand any correctness). Used levels must
  lie in 1 through max(1,n).
  Work on cover of degree `warp V n`, root coordinate z (so vertical
  coordinate downstairs is w=z^e).
* At one stage with a specified bound for total slopes, `Pay` says:
  we get arithmetic and archimedean control for all the corresponding
  depth-t knots, of arbitrary matrix
  size, at all mode counts D. Simultaneously the branches exist and are
  defined over any chosen number field taken large enough.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux MarkedSystems PuiseuxBounds HahnSeries

open Real Arith

variable [Digit] {V : Chapel} {I : Type}

/-- Fixed vertices per block. -/
abbrev Sites (V : Chapel) := V.J → Finset V.A

def usesLevel (n l : ℕ) : Prop := 1 ≤ l ∧ l ≤ max 1 n

/-- Vertical mesh. -/
def warp (V : Chapel) (n : ℕ) : ℕ+ :=
  ∏ j : V.J, ⟨Nat.card ((V.f j).group (max 1 n)), Nat.card_pos⟩

def baseKit (V : Chapel) (j : V.J) : Build V.A where
  C := (V.f j).C
  c := 0
  p := ⟨Digit.val, Fact.out⟩
  lowG := (V.f j).group 1
  lowF := (V.f j).levels 1

/-- A roster of slots. -/
structure Roster (V : Chapel) where
  X : Type
  [finite : Finite X]
  j : X → V.J
  l : X → ℕ
  kit (x : X) : Jet.Kit (V.f (j x)).C ((V.f (j x)).levels (l x))

attribute [instance] Roster.finite

def Roster.Ok (L : Roster V) (n : ℕ) : Prop := ∀ x, usesLevel n (L.l x)

/-- Use this roster for a gate frame at a stage, on mesh e. -/
def Roster.rig (L : Roster V) (a : Hour V I) (e : ℕ+) : Rig (baseKit V) where
  b := a.b
  u := a.u
  e := e
  J := L.X
  i := L.j
  W x := {
    G := (V.f (L.j x)).group (L.l x)
    F := (V.f (L.j x)).levels (L.l x)
    kit := L.kit x }

/-- Uniform rates (chosen after Sites and t).

* `rs`: radius in s
* `C`: pole allowance per mode
* `H`: cost per mode arch, arch slope limit
* `localCost`: coefficient for slope bound over a fixed prime
-/
structure Rates (V : Chapel) where
  rs : ℝ
  C : ℕ
  H : ℝ
  localCost : Option Nat.Primes → (V.A →+* qbar) → ℝ
  rs_pos : 0 < rs
  H_pos : 0 < H
  localCost_nonneg (v b) : 0 ≤ localCost v b

/-- Budget over fixed prime, per stage. -/
def Rates.localMax (R : Rates V) (a : Hour V I) (n : ℕ) (v : Option Nat.Primes) : ℝ :=
  R.localCost v a.b * if v.map (·.val) = some Digit.val then (1 + n : ℝ) else 1

/-- Stage's growth and height guarantees. -/
structure Pay (a : Hour V I) (n : ℕ) (W : Sites V) (e : ℕ+) (L : Roster V)
    (t : ℕ) (watch : (qbar →+* ℂ) → Prop)
    (rw : ℝ) (R : Rates V) (B : ℝ) (st : Stock) : Prop where
  reeds (j) {x} (hx : inside W ((L.rig a e).i j) x) :
    Nonempty ((L.rig a e).Tip V.sheet j x) ∧
    ∀ r : (L.rig a e).Tip V.sheet j x, r.Upper
  cash {K : Type} [Field K] [NumberField K] (φ : K →+* qbar)
    (hf : ∀ x ∈ st.S, x ∈ Set.range φ) :
    ∃ w : Wage K, (L.rig a e).Store V.sheet W t φ w R.C st.C ∧
      w.total ≤ B ∧
      (∀ σ, watch σ → w.a none (σ.comp φ) ≤ R.H) ∧
      ((∀ j, a.u j = 0 ∨ a.u j = Polynomial.X) →
        ∀ v σ, w.a v σ ≤ R.localMax a n v)
  bloom {σ} (h : watch σ) {s z : ℂ}
    (hs : ‖s‖ < R.rs) (nz : z ≠ 0) (hz : ‖z‖^e.val < rw) :
    (L.rig a e).Bloom V.sheet W t σ s z R.H st.H
  still (h : V.sheet = none)
    {D : ℕ} {X : Type} [Fintype X] [DecidableEq X] {g : Matrix X X (Puiseux Bool qbar)}
    (hg : Knot ((L.rig a e).Steps V.sheet W D) t g) (i j) :
    Silent true (g i j)

/-! ## Uniformity statement -/

structure Clean (a : Hour V I) (W : Sites V) : Prop where
  center (j) : FitArc (V.f j).C 0 a.b (a.u j)
  point (j x) : x ∈ W j → ∀ d ∈ (V.f j).C.holes, a.b x ≠ a.b d

/-- Center controls and (for spread motion) selected base coordinates.
Here and in `Sit`, M is a cap, not logarithmic. -/
structure Center (a : Hour V I) (T : Finset V.A) (M : ℝ)
    (σ : qbar →+* ℂ) : Prop where
  arc (j m) : ‖σ ((a.u j).coeff m)‖ ≤ M ^ m
  holes (j d) : d ∈ (V.f j).C.holes → d ≠ 0 → 1 ≤ M * ‖σ (a.b d)‖
  base (h : V.sheet ≠ none) (x) : x ∈ T → ‖σ (a.b x)‖ ≤ M

/-- Vertex controls. -/
structure Sit (a : Hour V I) (W : Sites V) (M : ℝ)
    (σ : qbar →+* ℂ) : Prop where
  norm (j x) : x ∈ W j → ‖σ (a.b x)‖ ≤ M
  holes (j x) : x ∈ W j → ∀ d ∈ (V.f j).C.holes,
    1 ≤ M * ‖σ (a.b x) - σ (a.b d)‖

def fund (a : Hour V I) (n : ℕ) (T : Finset V.A) : ℝ :=
  1 + (∑ x ∈ T, height (a.b x)) + n + arcCost a.u

/-- Growth and height theorem on this spread. -/
def Guidance (V : Chapel) : Prop :=
  ∃ T₀ : Finset V.A, ∀ M₀ : ℝ, 0 ≤ M₀ →
    ∃ rw : ℝ, 0 < rw ∧ rw ≤ 1 ∧
      ∀ (W : Sites V) (t : ℕ),
        ∃ (T : Finset V.A) (c : ℝ), 0 < c ∧
          ∀ M : ℝ, 0 ≤ M →
            ∃ R : Rates V,
              ∀ {I : Type} (a : Hour V I), Clean a W →
              ∀ (watch : (qbar →+* ℂ) → Prop),
                (∀ σ, watch σ →
                  Center a T₀ M₀ σ ∧ Center a T M σ ∧ Sit a W M σ) →
              ∀ (n : ℕ) (e : ℕ+) (L : Roster V) (B : ℝ),
                e = warp V n → L.Ok n → c * fund a n T ≤ B →
                ∃ st, Pay a n W e L t watch rw R B st

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

/-- Gate bounds, H and §11 and slope for *p-adic Schanuel*. -/
def GateBounds : Prop :=
  ∀ [Digit] (V : Chapel),
    (∃ c : ℝ, 0 < c ∧ ∀ n, Real.log (warp V n).val ≤ c * (1 + n)) ∧
    Guidance V

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
