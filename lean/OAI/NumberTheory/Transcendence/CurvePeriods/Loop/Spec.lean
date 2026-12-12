module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Armory.Defs
public import OAI.NumberTheory.Transcendence.CurvePeriods.RootI
public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Exchange

/-!
# Loop gate specification (paper 6 §i23)

The gate is to implement a loop simultaneously on

* a position or sheet register, via a modular action;
* the variables of a joint clock, via substitution by the loop's
  de Rham matrix on the slow variables.

The simultaneous action is mirrored at other embeddings, where
we must allow a larger noise set. We also use a buffer register.

Here we specify the property precisely (`Available`) and define a
class of primitive arms by it. In fact we require the property
even after the loop action has been inflated to another arm by
repetition as happens in tensor-product comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator

variable {K Y S : Type} [Field K] [NumberField K]
variable [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S]
variable {L V : ℕ} [NeZero V]

/-- State indices of loop gate.
Primary register: joint mask on scalar and slow variables.
Ancillaries: sheet and buffer. -/
abbrev State (p : Pace L) (Y S : Type) :=
  (aMask p Y).Idx × (S × Buffer p)

def cost (p : Pace L) : ℝ := lam L ^ 7 * p.N
def noise (p : Pace L) : ℝ := exp (-((lam L)⁻¹ ^ 3 * p.N))
def allowance (p : Pace L) (i : Samples L) : ℕ := ⌊lam L ^ 7 * (p.D i : ℝ)⌋₊

variable (i : RootI K) (A : Arm K Y) (v : InfinitePlace K)
variable (p : Pace L) (f : GL Y (ZMod V) →* Equiv.Perm S)

/-- de Rham matrix. -/
def dR (g : GL Y ℤ) : Matrix Y Y ℂ :=
  A.cmp.mat v * g.val.map (Int.castRingHom _) * (A.cmp.mat v)⁻¹

/-- Clock action. -/
def action (g : GL Y ℤ) :
    Matrix (aMask p Y).Idx (aMask p Y).Idx ℂ :=
  (aMask p Y).yLift (fun _ => (dR A v g)ᵀ)

def reduce (V : ℕ) (g : GL Y ℤ) : GL Y (ZMod V) :=
  GeneralLinearGroup.map (Int.castRingHom _) g

def step (V : ℕ) [NeZero V] (σ : qbar →+* ℂ) (g : GL Y ℤ) :
    GL Y (ZMod V) :=
  (A.orient_unit v σ V).unit⁻¹ * reduce V g * (A.orient_unit v σ V).unit

omit [NumberField K] in
theorem step_val (σ : qbar →+* ℂ) (g : GL Y ℤ) :
    (step A v V σ g).val =
      (A.orient v σ V)⁻¹ * g.val.map (Int.castRingHom _) * A.orient v σ V := by
  simp [step, reduce]

omit [NumberField K] in
@[simp] theorem step_high (g : GL Y ℤ) :
    step A v V (algebraMap qbar ℂ) g = reduce V g := by
  apply Units.ext
  simp [step_val, A.orient_high, reduce]

/-- Allowed move labels at cap `h` (an entry size bound). -/
def Allowed (h : ℕ) (g : GL Y ℤ) : Prop :=
  g.val.BlockUnitriangular A.grade ∧ (∀ x y, (g.val x y).natAbs ≤ h)

/-- Allowed blocks in the high model. -/
def highSpace (h : ℕ) (s t : S) :
    Submodule ℂ (Matrix (aMask p Y).Idx (aMask p Y).Idx ℂ) :=
  Submodule.span ℂ
    {M | ∃ z, Allowed A h z ∧ s = f (reduce V z) t ∧ M = action A v p z}

/-- Allowed blocks in the low regular component. -/
def lowSpace (h : ℕ) (σ : qbar →+* ℂ) (s t : S) :
    Submodule ℂ (Matrix (aMask p Y).Idx (aMask p Y).Idx ℂ) :=
  Submodule.span ℂ
    {M | ∃ z, Allowed A h z ∧ s = f (step A v V σ z) t ∧
      ∃ P Q, Clock.Filtered (allowance p) P ∧ Clock.Filtered (allowance p) Q ∧
        M = P * action A (i.move v σ) p z * Q}

/-- Intended simultaneous action on all registers. -/
def target (g : GL Y ℤ) : Matrix (State p Y S) (State p Y S) ℂ :=
  action A v p g ⊗ₖ
    ((Matrix.of fun s t => if s = f (reduce V g) t then (1 : ℂ) else 0) ⊗ₖ
      (1 : Matrix (Buffer p) (Buffer p) ℂ))

/-- Successful loop gate.
Base-coordinate estimates at high (inclusion) and all low embeddings. -/
structure Gate (g : GL Y ℤ) (h : ℕ) where
  mat : Matrix (State p Y S) (State p Y S) qbar
  clears : ∃ d, Den (cost p) d ∧ ∀ a b, IsIntegral ℤ (d * mat a b)
  house (σ : qbar →+* ℂ) : ‖mat.map σ‖ ≤ exp (cost p)
  model : Matrix (State p Y S) (State p Y S) ℂ
  high (s t) : cut model s t ∈ highSpace A v p f h s.1 t.1
  fault : ‖model - target A v p f g‖ ≤ exp (-5 * M p)
  precise : ‖mat.map (algebraMap qbar ℂ) - model‖ ≤ noise p
  low (σ : qbar →+* ℂ) (hσ : RootI.Good σ) :
    ∃ N B,
      (∀ s t, cut N s t ∈ lowSpace i A v p f h σ s.1 t.1) ∧
      Factors (exp (-200 * R L) * Fintype.card (State p Y S)) B ∧
      ‖mat.map σ - (N + B)‖ ≤ noise p

variable {i A v p f} in
/-- Increasing the cap. -/
def Gate.mono {g : GL Y ℤ} {h h' : ℕ}
    (a : Gate i A v p f g h) (hle : h ≤ h') :
    Gate i A v p f g h' :=
  { a with
    high := by
      intro s t
      refine Submodule.span_mono ?_ (a.high s t)
      rintro X ⟨z, ⟨hz, hb⟩, hx⟩
      exact ⟨z, ⟨hz, fun x y => (hb x y).trans hle⟩, hx⟩
    low := by
      intro σ hσ
      obtain ⟨N, B, hN, hB⟩ := a.low σ hσ
      refine ⟨N, B, fun s t => Submodule.span_mono ?_ (hN s t), hB⟩
      rintro X ⟨z, ⟨hz, hb⟩, hx⟩
      exact ⟨z, ⟨hz, fun x y => (hb x y).trans hle⟩, hx⟩ }

open Filter in
/-- Availability of loop gates uniformly for all free actions in a
given modulus range. -/
def Available (g : GL Y ℤ) : Prop :=
  ∃ c : ℕ,
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      ∀ {V : ℕ} [NeZero V], 2 ≤ V → V ≤ Pace.K L (depth L) →
      ∀ {S : Type} [Fintype S] [DecidableEq S] (f : GL Y (ZMod V) →* Equiv.Perm S),
        (∀ s, Function.Injective (fun z => f z s)) →
          Nonempty (Gate i A v p f g (2 ^ (c * R L)))

/-- Primitive arms supplying loop gates after any repetition. -/
def GatePrimitives : ArmClass where
  mem {K} _ _ i d _ _ A :=
    ∀ {v} {g : GL d ℤ}, g.val ∈ A.loop v →
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {B : Arm K Y} (r : ArmRepeat A B),
        Available i B v (r.liftGL g)

variable {i A v}

/-- Every loop action of an assembled comparison has the gate property. -/
theorem available_of_lifted (h : A.Lifted GatePrimitives i)
    {g : GL Y ℤ} (hg : g.val ∈ A.loop v) : Available i A v g := by
  obtain ⟨d, _, _, B, hB, r, M, hM, he⟩ := h hg
  let g' : GL d ℤ := (B.loop_tri hM).isUnit.unit
  rw [← show r.liftGL g' = g from Units.ext he]
  exact hB hM r

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
