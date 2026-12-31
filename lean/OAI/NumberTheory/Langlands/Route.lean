module

public import OAI.NumberTheory.Langlands.Search.Check
public import OAI.NumberTheory.Langlands.Search.Pool
public import OAI.NumberTheory.Langlands.Search.Scan
public import OAI.NumberTheory.Langlands.Grid.Cogrid

/-!
# Upper search route

Pointwise hypotheses at one scale. A route places a new tray of spikes and test after
each translation move; the choice can branch. A path consumes one axis per step. The
main quantitative inputs (`Step`) are:

* `M`, a price unit for this move;
* a budget upper bound for each new spike;
* a matched reserve, nearly predicting 0 on that spike before comparison and 1 after,
  paying nearly the unit;
* a shift comparison for each old spike, paying about the axis volume `p.v i` times
  the unit (tiny);
* a test comparison paying a fixed meter `V` times the unit. This is where we proceed
  recursively, lowering each compared test to a split test for the next step.

`Cheap` and `Moves` allow using near proxies for the upper budgets. Two error tolerances:
`tolerance n`, small enough to sum after volume losses for individual spikes;
and `r`, arbitrarily small but not necessarily polynomially.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

@[expose] public section

/-- Tolerance that tends to zero faster than subpower losses. -/
def tolerance (n : ℕ) : ℝ :=
  (N n : ℝ) ^ (-(1/100:ℝ))

structure Tray (g n : ℕ) (L : Type) [CompleteLattice L] where
  spike : Labels g n → Win g n → Score L
  proxy : Labels g n → Win g n → Score L

variable {g n : ℕ} {L S : Type} [CompleteLattice L] [CompleteLattice S]

/-- Proxy pool at a level offset. -/
def Tray.region (H : Score L → Score S) (x : Tray g n L) (z : ℝ) : S :=
  pool g n H x.proxy z

def Tray.exact (H : Score L → Score S) (x : Tray g n L) (z : ℝ) : S :=
  pool g n H x.spike z

variable [Ranked L]

/-- Levels have arbitrarily close approximations to complements. -/
def Split (f : Score L) : Prop :=
  ∀ t ε : ℝ, 0 < ε → ∃ v, rk (f.ge t ⊓ v) + gap ⊤ (f.ge t ⊔ v) < ε

def Proxy (g n : ℕ) (f f' : Score L) : Prop :=
  f'.L2 ∧ (f.d2 f') ^ 2 ≤ den L * ((T g n : ℝ)⁻¹) ^ 10

/-- Fit within a negligible fraction of a price unit after replacing by a close proxy. -/
def Moves (H : Score L → Score S) (h : S → EReal) (g n : ℕ) (M : ℝ)
    (f : Score L) : Prop :=
  ∃ f', Proxy g n f f' ∧ Cheap H h f' (M * tailBase g n ^ 2)

structure IsSpike (p : Cfg g n) (f : Score L) : Prop where
  range : f.InRange 0 1
  mean : f.mean = den L * p.m
  sq : f.pair f = den L * p.σ ^ 2

/-- Gaussian prediction at the target spike. -/
def predict (p : Cfg g n) (f target : Score L) : ℝ :=
  f.pair target / den L / p.m

/-- Admissible tray at stage `i`. Each function depends only on the unconsumed labels. -/
structure Tray.OK (p : Cfg g n) (i : ℕ) (x : Tray g n L) : Prop where
  shape (l s) : IsSpike p (x.spike l s)
  close (l s) : Proxy g n (x.spike l s) (x.proxy l s)
  depends (l l' : Labels g n) :
    (∀ j : Ax g, i ≤ j.val → l j = l' j) →
      x.spike l = x.spike l' ∧ x.proxy l = x.proxy l'

/-- Shift is allowed to round to a spike with near perfect correlation. -/
structure Near (p : Cfg g n) (f target : Score L) : Prop where
  range : f.InRange 0 1
  sq : f.pair f = den L * p.σ ^ 2
  pair :
    den L * p.σ ^ 2 * (1 - 1 / ((B n : ℝ)^3 * (T g n : ℝ)^2)) ≤ f.pair target

/-- At the terminal stage, one stationary scan group predicting high test. -/
structure Done (p : Cfg g n) (r : ℝ) (x : Tray g n L) (test : Score L) : Prop where
  grid (l) : Grid.Cogrid (x.spike l)
  pair (l s t) :
    (x.spike l s).pair (x.spike l t) = den L * p.σ ^ 2 * overlap g n s t
  high (l s) : 1 - r ≤ predict p test (x.spike l s)

def gridTogether (Y : Score L) (reserve : Finset (Score L)) : Prop :=
  Grid.Cogrid (fun
    | none => Y
    | some (j : ↥reserve) => j.val)

variable [Ranked S] (H : Score L → Score S) (h : S → EReal) (p : Cfg g n)

def HasReserve (M : ℝ) (Y : Score L) : Prop :=
  ∃ R : Finset (Score L),
    R.card ≤ T g n ∧
    gridTogether Y R ∧
    (∀ f ∈ R, f.InRange 0 1 ∧ Moves H h g n M f ∧ predict p f Y ≤ tolerance n) ∧
    canPay H h (M * (1 - tolerance n)) (tailBase g n ^ 2)
      (fun f g' => f ∈ R ∧ g'.InRange 0 1 ∧ 1 - tolerance n ≤ predict p g' Y)

structure StepAt (r V : ℝ) (i : Ax g)
    (x y : Tray g n L) (test : Score L) (next : Score L → Prop) (M : ℝ) : Prop where
  pos : 0 < M
  ok : y.OK p (i.val + 1)
  cheap (l s) : Cheap H h (x.proxy l s) (M * tailBase g n ^ 2)
  budget (l s) : Budgeted H h p.Λ (y.proxy l s) (p.m * M * (1 + tolerance n))
  reserve (l s) : HasReserve H h p M (y.spike l s)
  shift (l s) :
    canPay H h (M * p.v i * (1 - r)) (tailBase g n ^ 2)
      (fun f g' => (∃ l' s', Near p f (y.spike l' s')) ∧ g' = x.spike l s)
  moves : Moves H h g n M test
  advance :
    canPay H h (M * (V - r)) (tailBase g n ^ 2)
      (fun f g' => f = test ∧ g'.InRange 0 1 ∧ ∃ t ≤ g', Split t ∧ next t)

def Step (r V : ℝ) (i : Ax g)
    (x y : Tray g n L) (test : Score L) (next : Score L → Prop) : Prop :=
  ∃ M, StepAt H h p r V i x y test next M

end

public section

variable {g n : ℕ} {L S : Type} [CompleteLattice L] [CompleteLattice S] [Ranked L] [Ranked S]
  (H : Score L → Score S) (h : S → EReal) (p : Cfg g n)
  (r : ℝ) (V : Ax g → ℝ)

/-- Recursive route through all remaining axes, branching over tests. -/
def Route (i : ℕ) (x : Tray g n L) (test : Score L) : Prop :=
  x.OK p i ∧ test.InRange 0 1 ∧
  if hi : i < g + 1 then
    ∃ y, Step H h p r (V ⟨i,hi⟩) ⟨i,hi⟩ x y test (fun t => Route (i+1) y t)
  else Done p r x test
termination_by g + 1 - i

variable {H h p r V} {i : ℕ} {x : Tray g n L} {test : Score L}

lemma route_step (hi : i < g + 1) :
    Route H h p r V i x test ↔
      x.OK p i ∧ test.InRange 0 1 ∧
      ∃ y, Step H h p r (V ⟨i,hi⟩) ⟨i,hi⟩ x y test (Route H h p r V (i+1) y) := by
  rw [Route, dite_eq_left hi]

lemma route_done (hi : g + 1 ≤ i) :
    Route H h p r V i x test ↔
      x.OK p i ∧ test.InRange 0 1 ∧ Done p r x test := by
  rw [Route, dite_eq_right (not_lt.mpr hi)]

lemma Route.ok (hr : Route H h p r V i x test) : x.OK p i := by
  rw [Route] at hr
  exact hr.1

lemma Route.range (hr : Route H h p r V i x test) : test.InRange 0 1 := by
  rw [Route] at hr
  exact hr.2.1

end

end OAI.NumberTheory.Langlands.Search
