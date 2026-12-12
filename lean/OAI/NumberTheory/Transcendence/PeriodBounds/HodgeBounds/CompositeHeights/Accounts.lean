module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.UniformEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.StageCost


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open CompositeHeights VolumeComparison Puiseux OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable [Digit] {V : Chapel} {I : Type}

/-- Cap on levels of booked covering spaces. -/
def bandLimit (k : ℝ) (D : ℕ) :=
  ⌊D * Real.log k⌋₊

/-- Common root degree. -/
def bandRoot (V : Chapel) (k : ℝ) (D : ℕ) :=
  warp V (bandLimit k D)

/-- Uniform knot depth for an loopData. -/
def RouteSelection.beats (g : RouteSelection V) : ℕ :=
  (∑ j, ∑ i, (2*g.len j i+1)) + 8

/-- Monitored embeddings: realized by some tuned-in choice. -/
def Hour.watched (a : Hour V I) (g : RouteSelection V) (σ : qbar →+* ℂ) : Prop :=
  ∃ i, ∃ p : a.Choice i, a.TunedIn p g ∧ σ = p.σ

namespace ArithmeticGates

variable {a : Hour V I} {t : Tent V} {J : Type} [Finite J]
variable {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}

def roster (q : ArithmeticGates t l) : Roster V where
  X := (j : J) × (b j).B
  j x := (b x.1).key x.2
  l x := (l x.1).bar
  kit x := (q.loopData x.1).kits x.2

/-- Rig of all titles. -/
def podium (q : ArithmeticGates t l) : Rig (baseKit V) :=
  q.roster.rig a q.e

end ArithmeticGates

/-- Accounts recipe with specified uniform rates. -/
structure Ledger (R : Rates V) (t : Tent V) (a : Hour V I) (k : ℝ) (D N : ℕ)
    (budget : ℝ) (fixed : FixedList) : Prop where
  rw : t.rw ≤ 1
  log : Real.log (bandRoot V k D).val ≤ N * Real.log k
  radius : t.rs ≤ R.rs
  pole : R.C * (1 + t.C) ≤ N
  arch : R.H * (1 + t.C) ≤ N
  fix : ∀ v ∈ fixed, (∀ j, a.u j = Polynomial.X) ∧
    R.localMax a (bandLimit k D) v ≤ N * budget
  pay (u : Roster V) : u.Ok (bandLimit k D) →
    ∀ e, e = bandRoot V k D →
      ∃ st, Pay a (bandLimit k D) t.g.vertices e u t.g.beats (a.watched t.g)
        t.rw R (N * budget) st

def Accounts (t : Tent V) (a : Hour V I) (k : ℝ) (D N : ℕ)
    (budget : ℝ) (fixed : FixedList) : Prop :=
  ∃ R, Ledger R t a k D N budget fixed

namespace Accounts

variable {t : Tent V} {a : Hour V I} {k : ℝ} {D N : ℕ}
    {budget : ℝ} {fixed : FixedList}

lemma rw (h : Accounts t a k D N budget fixed) : t.rw ≤ 1 :=
  h.elim fun _ h => h.rw

lemma log (h : Accounts t a k D N budget fixed) :
    Real.log (bandRoot V k D).val ≤ N * Real.log k :=
  h.elim fun _ h => h.log

end Accounts

open scoped Alphabet Matrix.Norms.L2Operator

/-- Adaptation of `Listen` but with stepwise growth instead of deck and accuracy. -/
structure WindingLayout.LoopData.Amplified {a : Hour V I} {t : Tent V} {b : TestBlocks V} {l : WindingLayout b a}
    {e : ℕ+} (m : l.LoopData t e)
    {i : I} (p : a.Choice i) (N W : ℝ) : Prop where
  tone (s w : ℂ) (h : t.Audible e s w) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) :
    m.Tone p s w l v d ((N * d + W) * (1 - Real.log (‖w‖ ^ e.val)))
  hol (s w : ℂ) (h : t.Audible e s w) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) (x y) :
    DifferentiableAt ℂ (fun z : ℂ × ℂ => (m.listen p z.1 z.2 l v d).val x y) (s,w)
  static (motion : V.sheet = none) (s w : ℂ) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) :
    m.listen p s w l v d = m.listen p 0 w l v d
  step (D : l.Hears t p e) (s w : ℂ) (h : t.Audible e s w)
    {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) (j k x y) :
    ‖(D.performance m.rig h).step m.kits t.normalize t.C l v d j k x y‖ ≤
      Real.exp ((N * d + W) * (1 - Real.log (‖w‖ ^ e.val)))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

/-- Accounts at all venues with the hypotheses. -/
def Abacus : Prop :=
  ∀ [Digit] {V : Chapel} [T2Space V.T] {I ι : Type} [Finite I] [Nonempty I]
    {u : Ultrafilter ι} (k : LogScale u) (a : ι → Hour V I) (m : Stage V) (normalize : Bool),
    ControlledChoices a u m normalize → Venue k a m normalize Accounts

/-- Rates can be fixed per gig. -/
def FixedAbacus : Prop :=
  ∀ [Digit] {V : Chapel} [T2Space V.T] {I ι : Type} [Finite I] [Nonempty I]
    {u : Ultrafilter ι} (k : LogScale u) (a : ι → Hour V I) (m : Stage V) (normalize : Bool),
    ControlledChoices a u m normalize → ∃ R : RouteSelection V → CompositeHeights.Rates V,
      Venue k a m normalize (fun t => Ledger (R t.g) t)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
