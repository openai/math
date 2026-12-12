module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LiftedGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.BitCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.BitConstants
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation

/-!
# Thermal bit estimate and pairing trick

*Arithmetic estimates* F.3, *p-adic Schanuel*. Also fourierGateBounds fees.

We use elementary shears already at the first step on three bits rather
than starting with two-mode exterior shear. Three occupation bits:
bit, fresh bit (same temperature u), fresh bit (temperature l).
Only the last needs controlled diagonal special unitaries.
Cf. OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation Shear ComplexGL

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Embed a pairwise operation by choosing pairs; specifies two
prescribed pairs and allows any pairing/order on the remaining letters. -/
def Fits (i j : Q) (e : Equiv.Perm (Q × Bit)) : Prop :=
  e (i,0) = (i,0) ∧ e (i,1) = (j,0) ∧
  e (j,0) = (i,1) ∧ e (j,1) = (j,1)

/-- Pricing predicate takes operation and budget in page units. -/
abbrev Bid (Λ Q : Type) [Fintype Q] [DecidableEq Q] :=
  (Λ → ComplexGL Q) → ℝ → Prop

variable {Λ : Type}

def Drives (bid : Bid Λ Bit) (a : Λ → ℝ) : Prop :=
  bid (fun z => diag (tick 0 (a z))) 0

/-- The thermal estimate (given u and l bounded by R).
Merely two phase controls suffice; additionally give the
all-controls corollary in convenient form.
Supplement: the joint gates and bounded length for the method. -/
structure Transmission (k R : ℝ)
    (hot cold : Bid Λ Bit) (joint : Bid Λ PairIndex) : Prop where
  bounded_control {a : ℝ} (ha : 0 ≤ a) {c d : Λ → ℝ} (hc : Drives cold c) (hd : Drives cold d)
    {f : Λ → ℂ} (s : Split (Real.exp (-a*k)) c d f) {i j} (h : i ≠ j) :
    hot (fun z => additive h (f z)) (Low.price R a)
  shear {a : ℝ} (ha : 0 ≤ a) {L : Type} (key : Λ → L)
    (ctrl : ∀ θ : L → ℝ, Drives cold (θ ∘ key))
    {f : L → ℂ} (hf : ∀ z, ‖f z‖ ≤ Real.exp (-a*k)) {i j} (h : i ≠ j) :
    hot (fun z => additive h (f (key z))) (Low.price R a)
  anchor {a : ℝ} (ha : 0 ≤ a) (r : OffDiagonal) :
    joint (fun _ => additive r.ne (Real.exp (-(a/2)*k) : ℝ)) (Low.price R a / 24)
  phase {c} (hc : Drives cold c) : joint (fun z => backTick 0 (c z)) 0
  cancel {f : Λ → ℂ} (bdd : ∃ M, ∀ z, ‖f z‖ ≤ M)
    {i j} (h : i ≠ j) (p : ℝ) :
    joint (fun z => aim (additive h (f z))) p ↔ hot (fun z => additive h (f z)) p

def firstPair (w : ℂ) : ComplexGL Bit := additive (show (0 : Bit) ≠ 1 by decide) w

/-- Supplement for pairing trick (any Q). In particular pass from
bit estimate to any prescribed pair. -/
structure Coupler
    (small : Bid Λ Bit) (target : Bid Λ Q) (both : Bid Λ (Q × Bit)) : Prop where
  unitary (g) (h : Uni g) : both (fun _ => g) 0
  parallel (f : Λ → ℂ) (p : ℝ) :
    small (fun z => firstPair (f z)) p → both (fun z => together Q (f z)) p
  discard {f : Λ → ℂ} (bdd : ∃ M, ∀ z, ‖f z‖ ≤ M)
    {i j} (h : i ≠ j) (p : ℝ) :
    both (fun z => (additive h (f z)).kronecker 1) p ↔ target (fun z => additive h (f z)) p
  transfer {f : Λ → ℂ} (bdd : ∃ M, ∀ z, ‖f z‖ ≤ M)
    {i j} (h : i ≠ j) {p : ℝ} :
    small (fun z => firstPair (f z / 2)) p → target (fun z => additive h (f z)) (2*p)

section
variable [InterpolationSystem] [Digit] {F : ThermalInput} [F.Policy] {m n : ℕ}
local notation "S" => Dome F.C F.Bin

/-- Pair page states. -/
abbrev joinState {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (x : S (F.page n I)) (y : S (F.page n J)) :=
  run (F.zipG n I J) (x ⊠ y)

/-- Joint page. -/
abbrev Cart.join {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (c : Cart m (fun _ => F.page n I)) (d : Cart m (fun _ => F.page n J)) :
    Cart m (fun _ => F.page n (I × J)) :=
  (c.pair d).turn (fun _ => invG (F.zipG n I J))

/-- Conditional action and pricing in page units at replica stage m. -/
def rate {X : Track F} [Nonempty Q]
    (c : Cart m X) (x : F.room c.reel)
    (d : Cart m (fun _ => F.page n Q)) (y : F.room d.reel) :
    Bid (Route n X) Q :=
  fun g p => (c.pair d).Deal (x ⊠ y) (route g) (p * F.unit n / F.unit m)

variable (F) [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]

structure Forecast : Prop where
  base (n : ℕ) {X : Safe F.b.arch} (x : S X)
    {u l R} (hu : |u| ≤ R) (hl : |l| ≤ R) :
    let b := quantumWire F n Bit u
    let d := quantumWire F n Bit l
    Transmission F.k R (Paid x b) (Paid x d) (Paid x (joinState (joinState b b) d))
  base_pair (n : ℕ) {X : Safe F.b.arch} (x : S X)
    (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] (u : ℝ) :
    let b := quantumWire F n Bit u
    let d := quantumWire F n Q u
    Coupler (Paid x b) (Paid x d) (Paid x (joinState d b))
  fourierGateBounds {m n : ℕ} {X : Track F} (c : Cart m X) (x : F.room c.reel)
    (b d : QuantumRegister F m Bit n)
    {u l R : ℝ} (hu : |u| ≤ R) (hl : |l| ≤ R) :
    Transmission F.k R (rate c x b.bed (b.ice u)) (rate c x d.bed (d.ice l))
      (rate c x ((b.bed.join b.bed).join d.bed) ((b.ice u ⊠ b.ice u) ⊠ d.ice l))
  elevated_pair {m n : ℕ} {X : Track F} (c : Cart m X) (x : F.room c.reel)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (b : QuantumRegister F m Bit n) (d : QuantumRegister F m Q n) (u : ℝ) :
    Coupler (rate c x b.bed (b.ice u)) (rate c x d.bed (d.ice u))
      (rate c x (d.bed.join b.bed) (d.ice u ⊠ b.ice u))

end

structure Coupling (Q : Type) [Fintype Q] [DecidableEq Q] (i j : Q) (h : i ≠ j) : Prop where
  signs_unitary : Uni (diag (signs i j))
  fit : Fits i j (pairer i j)
  sign (w : ℂ) :
    diag (signs i j) * together Q w * (diag (signs i j))⁻¹ =
    block (fun q => firstPair (if q = i ∨ q = j then w else -w))
  pair (e : Equiv.Perm (Q × Bit)) (he : Fits i j e) (w : ℂ) :
    let g := together Q (w/2)
    let d := diag (signs i j)
    perm e * ((d * g * d⁻¹) * g) * (perm e)⁻¹ = (additive h w).kronecker 1

structure BitPhaseLaws : Prop where
  tick_su (t : ℝ) :
    Uni (diag (tick 0 t)) ∧ (diag (tick 0 t)).val.det = 1
  splits {L : Type} {d : ℝ} (hd : 0 < d) {f : L → ℂ} (hf : ∀ z, ‖f z‖ ≤ d) :
    ∃ a b, Split d a b f
  word {L : Type} {k a : ℝ} {c d : L → ℝ} {f : L → ℂ}
    (s : Split (Real.exp (-a*k)) c d f) {i j} (h : i ≠ j) :
    Reached (supplies (Real.exp (-(a/2)*k)) c d)
      (fun z => aim (additive h (f z))) 56
  coupling (Q : Type) [Fintype Q] [DecidableEq Q] (i j : Q) (h : i ≠ j) :
    Coupling Q i j h
  unitary (F : ThermalInput) (n) (X : Safe F.b.arch) {Q : Type}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (g : Lane F n X → ComplexGL Q) (h : ∀ z, Uni (g z)) :
    BoundedSurj (mail g)
  prices [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] :
    Forecast F

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
