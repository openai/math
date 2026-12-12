module

public import OAI.Yamabe.Continuation.FixedLocusSplitting
public import OAI.Yamabe.Continuation.PerturbedEquation
public import OAI.Yamabe.Gauge.SobolevOrder

/-!
The full and circle-fixed problems form layers indexed by charge.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.Continuation.DegreeComparison
open Manifolds Monopole RoundSphere Clutching Gauge ResolventProbe PerturbedEquations Filter Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

/-- Formal dimension of a layer, without parameters. -/
@[expose]
def NegativeCharge.expectedDimension (k : NegativeCharge) : ℤ :=
  -10 - 2 * k.val 0 - 12 * k.val 1 + 4 * k.val 2

theorem NegativeCharge.dim_even (k : NegativeCharge) : Even k.expectedDimension := by
  unfold NegativeCharge.expectedDimension
  exact ⟨-5 - k.val 0 - 6 * k.val 1 + 2 * k.val 2, by omega⟩

theorem NegativeCharge.dim_top : NegativeCharge.top.expectedDimension = 0 := rfl

theorem NegativeCharge.le (k : NegativeCharge) : k.val ≤ targetCharges := by
  intro i
  have := k.property i
  show k.val i ≤ -1
  omega

venue X (Rn 4)
variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
variable {P : Bundle X SO4} (r : ChargeRepresentatives P) (q : ℝ → Equation X)

/-- Ambient affine problem, restricted to the free stratum via freeOpen. -/
@[expose]
def L (k : NegativeCharge) : EquationLayer (Source P) where
  G := SobolevGaugeGroup (r.representative k.val) (gaugeOrder + 2)
  X := ConfigurationSpace (r.representative k.val) (gaugeOrder + 1)
  Y := OutputSpace (r.representative k.val) gaugeOrder
  a := configurationAction (r.representative k.val) (gaugeOrder + 1)
  b := outputRepresentation (r.representative k.val) gaugeOrder
  d := k.expectedDimension
  f t := monopoleMap (r.representative k.val) (q t) gaugeOrder
  probe σ t := σ.configurationOperator (q t) (r.representative k.val) gaugeOrder
  U := freeLocus (r.representative k.val) (gaugeOrder + 1)

/-- Region with trilinear spinor nonzero as a section; has two strata. -/
@[expose]
def T (k : NegativeCharge) : Set (L r q k).X :=
    trilinearLocus (r.representative k.val) (gaugeOrder + 1)

variable {r q} (c : Compactification r q gaugeOrder)

def observation (k : NegativeCharge) : (L r q k).a.OrbitSpace → ℕ → ℝ := c.obs k.val

variable (s : ParameterStage (Source P))

private def weight (p : s.parameters) (i : s.L) : ℝ := s.weight i p

omit [Model X (Rn 4)] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] [ConnectedSpace X] in
private theorem continuous_weight : Continuous (weight s) :=
  continuous_pi fun i => (s.weight i).continuous

include c in
omit [BorelSpace X] [Boundaryless X] [ConnectedSpace X] in
/-- Trilinear present, including in the forced equation, at each
charge: this feeds the assumption that all solutions are in `T`. -/
theorem tri (k : NegativeCharge) (p : s.parameters) (x : (L r q k).X)
    (hx : (L r q k).eval s p x = 0) :
    x ∈ T r q k :=
  c.mem_trilinearLocus (g := s.labels) (t := s.time p) (w := weight s p) k.le hx

include c in
omit [BorelSpace X] [Boundaryless X] [ConnectedSpace X] in
theorem roots_tri (t : ℝ) (k : NegativeCharge) (x : (L r q k).X) (hx : (L r q k).f t x = 0) :
    x ∈ T r q k :=
  tri c (ParameterStage.base _) k t x ((eval_base _ t x).trans hx)

omit [BorelSpace X] [Boundaryless X] [ConnectedSpace X] in
theorem sound : (chargeFamily (L r q) (observation c) s).Compactness NegativeCharge.rank where
  continuous k := c.continuous_obs k.val
  separates {k k' p z z'} hz hz' e :=
    Subtype.ext (c.eq_charge (g := s.labels) (t := s.time p) (w := weight s p)
      (z := z) (z' := z') hz hz' e)
  inj {k p z z'} hz hz' e :=
    c.eq_sol (g := s.labels) (t := s.time p) (w := weight s p) (k := k.val) hz hz' e
  stable u k p p₀ z hz hp := by
    obtain ⟨k₁, hk₁⟩ := c.charges (g := s.labels) (k := fun i => (k i).val) (z := z) u
      ((s.time.continuous.tendsto p₀).comp hp)
      (((continuous_weight s).tendsto p₀).comp hp)
      (fun i => (k i).le) hz
    obtain ⟨i, rfl⟩ := hk₁.exists
    exact ⟨k i, hk₁.mono fun _ => Subtype.ext⟩
  compact u k p p₀ z hz hp := by
    rcases c.converges (g := s.labels) (k := k.val) (z := z) u
        ((s.time.continuous.tendsto p₀).comp hp)
        (((continuous_weight s).tendsto p₀).comp hp)
        k.le (.of_forall hz) with stays | ⟨k', hk', drops⟩
    · exact .inl stays
    · let l : NegativeCharge := ⟨k', fun i => (hk'.le i).trans_lt (k.property i)⟩
      exact .inr ⟨l, NegativeCharge.rank_strict hk', drops⟩

end Yamabe.Continuation.DegreeComparison

end

end

end OAI
