module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Generation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Graphs
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Arc
public import OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.Specialization
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CommonSpread

/-!
# Detector windows and operator tests

*Arithmetic estimates* §8 L19654–731, including Lemma 8.10.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

open Groups (FI)
open PeriodDetection

/-- A detector window around a chosen K-point. The window gives local
data; we do not even need a moving exact sequence (just `E`, and
a quotient map at the center). Étale patch, panel and passage through
the chosen point. The parameter fiber used here is only used as a germ
at this point. -/
structure Window (K : IntermediateField ℚ ℂ) where
  H : Hall
  J : Hall
  f : Hom J H
  σ : Type
  [small : Fintype σ]
  patch : Patch σ f
  e : FI
  E : Panel 2 J e
  D : Desk K
  g : Pass D J
  presents : (E.pull g).Presented
  v : FI
  V : Slot 2 K v
  π : Matrix v e K
  i : ℤ

attribute [instance] Window.small

variable {K : IntermediateField ℚ ℂ}

namespace Window

variable (W : Window K)

def ambient : Slot 2 K W.e :=
  ⟨W.D, W.E.pull W.g, W.presents⟩

def point : W.J.Mark :=
  W.g.lift W.D.zero

/-- Detection and seed hypotheses, and compatible quotient. -/
structure Valid (liberal : Bool) : Prop where
  sound : W.E.Sound
  guard : liberal = false → W.E.Presented
  seed : W.E.toHodgeSystem.Seeded
  map : W.ambient.Map W.V W.π
  epi : Function.Surjective W.π.mulVec
  sniffs : Sniffs W.i W.E (map.β.map (algebraMap ℚ ℂ)).mulVecLin
    W.V.fiber.F W.point (W.patch.fiber W.point)

def moving : Set (ModuleFlag K⸨X⸩ W.e) :=
  {F | ∃ b : W.σ → ℚ, W.patch.HasArcFlag W.g W.E (ray b) F}

/-- Recording that the target is a subquotient. -/
structure RouteTo {n : Type} [DecidableEq n] [Fintype n] (target : Slot 2 K n) where
  p : FI
  P : Slot 2 K p
  J : Matrix W.v p K
  ρ : Matrix n p K
  inc : P.Map W.V J
  inj : Function.Injective J.mulVec
  map : P.Map target ρ
  epi : Function.Surjective ρ.mulVec

end Window

/-- Separation and one-step generation (L19654–61, 19680–86).
Use with `Optics` etc for arc transport, lifting and separation
of Taylor coefficients. -/
structure Window.Separates (W : Window K) (liberal : Bool) : Prop where
  exists_flag (b : W.σ → ℚ) : ∃! F, W.patch.HasArcFlag W.g W.E (ray b) F
  seeds (F) : F ∈ W.moving →
    W.ambient.IsSeed liberal F ∧ W.ambient.GenL liberal F ∧ F (-W.i) = ⊤
  separates : (⨅ F ∈ W.moving, F (1 - W.i)) = ⊥
  intersection : ∃ s ⊆ W.moving, s.Nonempty ∧ s.Finite ∧
    (⨅ F ∈ s, F) = ModuleFlag.jump (-W.i)
  ambient : W.ambient.GenL liberal (ModuleFlag.jump (-W.i))
  quotient :
    ModuleFlag.map (castL W.π) (ModuleFlag.jump (-W.i)) = ModuleFlag.jump (-W.i) ∧
    W.V.GenL liberal (ModuleFlag.jump (-W.i))
  induces {n : Type} [DecidableEq n] [Fintype n] {Z : Slot 2 K n}
      (r : W.RouteTo Z) :
    ModuleFlag.comap (castL r.J) (ModuleFlag.jump (-W.i)) = ModuleFlag.jump (-W.i) ∧
    r.P.GenL liberal (ModuleFlag.jump (-W.i)) ∧
    ModuleFlag.map (castL r.ρ) (ModuleFlag.jump (-W.i)) = ModuleFlag.jump (-W.i) ∧
    Z.GenL liberal (ModuleFlag.jump (-W.i))

/-- An instance of the operator test (L19695–723).
Any detector germ, route and choice of flags as indicated. -/
structure Challenge (liberal : Bool) {x : Type} [DecidableEq x] [Fintype x]
    (X : Slot 2 K x) (m : ℕ) where
  U : Slot 2 K Unit
  unit : U.IsUnit
  Z : Slot 2 K (x ⊕ Unit)
  sum : X.IsSum U Z
  W : Window K
  valid : W.Valid liberal
  full : Z.fiber.F (1 + m - W.i) = ⊤
  route : W.RouteTo Z
  S : Set K⟦X⟧
  graphs : GraphSet liberal S
  je : ℤ
  jx : ℤ
  ju : ℤ

variable {liberal : Bool}
variable {x : Type} [DecidableEq x] [Fintype x] {X : Slot 2 K x} {m : ℕ}

def Challenge.Test (B : Challenge liberal X m) (T : Trial K B.W.e x) : Prop :=
  Passes B.W.π B.route.J B.route.ρ B.W.moving B.S m B.je B.jx B.ju T

/-- The records really are subobjects: the kernel and the pullback
embedded as the relation R. Also, given any de Rham presentation
of one of the subobjects by an inclusion matrix, passage to the
lattice yields the corresponding formula. -/
structure Challenge.Records (B : Challenge liberal X m) : Prop where
  kernel : ∃ (h : FI) (H : Slot 2 K h) (N : Matrix B.W.e h K),
    H.Map B.W.ambient N ∧ Function.Injective N.mulVec ∧
      Function.Exact N.mulVec B.W.π.mulVec
  relation :
    ∃ (EP : Slot 2 K (B.W.e ⊕ B.route.p)) (EZ : Slot 2 K (B.W.e ⊕ (x ⊕ Unit))),
      B.W.ambient.IsSum B.route.P EP ∧ B.W.ambient.IsSum B.Z EZ ∧
    ∃ (r : FI) (R : Slot 2 K r) (N : Matrix (B.W.e ⊕ B.route.p) r K),
      let d := fromCols B.W.π (-B.route.J)
      let q := fromBlocks (1 : Matrix B.W.e B.W.e K) 0 0 B.route.ρ
      let i := q * N
      EP.Map B.W.V d ∧ EP.Map EZ q ∧
      R.Map EP N ∧ Function.Injective N.mulVec ∧ Function.Exact N.mulVec d.mulVec ∧
      R.Map EZ i ∧ Function.Injective i.mulVec ∧
      ∀ u z a, InRecord B.W.π B.route.J B.route.ρ u z a ↔
        Sum.elim u (Sum.elim z a) ∈ Set.range i.mulVec
  kernel_base {h : Type} [DecidableEq h] [Fintype h] (N : Matrix B.W.e h K) :
    Function.Injective N.mulVec → Function.Exact N.mulVec B.W.π.mulVec →
      Function.Injective (castA N).mulVec ∧
      Function.Exact (castA N).mulVec (castA B.W.π).mulVec
  relation_base {r : Type} [DecidableEq r] [Fintype r] (N : Matrix (B.W.e ⊕ (x ⊕ Unit)) r K) :
    Function.Injective N.mulVec →
    (∀ u z a, InRecord B.W.π B.route.J B.route.ρ u z a ↔
      Sum.elim u (Sum.elim z a) ∈ Set.range N.mulVec) →
    Function.Injective (castA N).mulVec ∧
      ∀ u z a, InRecord (castA B.W.π) (castA B.route.J) (castA B.route.ρ) u z a ↔
        Sum.elim u (Sum.elim z a) ∈ Set.range (castA N).mulVec

/-- Direct sum coordinates after doubling via graph tensor. -/
def Double {n : Type} [DecidableEq n] [Fintype n]
    (Y : Slot 2 K n) (Z : Slot 2 K (PairIx × n)) : Prop :=
  ∀ g : PairIx, ∃ p i, Z.Map Y p ∧ Y.Map Z i ∧
    (∀ v j, (p *ᵥ v) j = v (g,j)) ∧
    (∀ v g' j, (i *ᵥ v) (g',j) = if g = g' then v j else 0)

/-- Availability mirroring `Tests`, `D` to host the graph flags. -/
def Available (liberal : Bool) (S : Set K⟦X⟧) (D : Slot 2 K PairIx) :
    ℕ → ∀ {n : Type} [DecidableEq n] [Fintype n], Slot 2 K n → ModuleFlag K⸨X⸩ n → Prop
  | 0, _, _, _, Y, F => Y.GenL liberal F
  | q+1, _, _, _, Y, F => Y.GenL liberal F ∧
      ∃ Z, D.IsTensor Y Z ∧ Double Y Z ∧
        ∀ a ∈ S, Available liberal S D q Z ((ModuleFlag.graph a).tensor F)

/-- Iterated commutator with scalar multiplication. -/
def differences {R : Type} [CommRing R] {E : Type} [AddCommGroup E] [Module R E]
    (T : E → E) : List R → E → E
  | [] => T
  | a :: w => fun v => differences T w (a • v) - a • differences T w v

def Bounded {K : Type} [Field K] [CharZero K] {e x : Type}
    (T : Trial K e x) (p : ℕ) : Prop :=
  ∀ w : List K⟦X⟧, w.length = p + 1 →
    differences T.ambient w = 0 ∧ differences T.target w = 0 ∧ differences T.unit w = 0

/-- Conclusions for a challenge.
`order` is the operator lemma. We include commutator facts,
as suggested by L19690–3. -/
structure Challenge.Conclusions (B : Challenge liberal X m) : Prop where
  records : B.Records
  tests :
    ∃ D : Slot 2 K PairIx, B.U.IsSum B.U D ∧
      (∀ a ∈ B.S, D.GenL liberal (ModuleFlag.graph a)) ∧ ∀ q : ℕ,
      (∀ F ∈ B.W.moving, Available liberal B.S D q B.W.ambient F) ∧
      Available liberal B.S D q B.W.ambient (ModuleFlag.jump B.je) ∧
      Available liberal B.S D q X (ModuleFlag.jump B.jx) ∧
      Available liberal B.S D q B.U (ModuleFlag.jump B.ju)
  order (C : Coords K) (T) : B.Test T → T.target ∈ C.orders X.matrix m
  bound (T) : B.Test T → Bounded T m
  leading (T) : B.Test T → ∀ p ≤ m, Bounded T p →
    ∀ w : List K⟦X⟧, w.length = p →
      ∃ c : K⟦X⟧,
        (∀ v, differences T.target w v = c • v) ∧
        (∀ v, differences T.unit w v = c • v)

/-- A choice of trial coming from operators coherent on objects. -/
def Challenge.Coherent (B : Challenge liberal X m) (T : Trial K B.W.e x) : Prop :=
  ∃ Q : ∀ {n : Type} [DecidableEq n] [Fintype n], Slot 2 K n → Op K n,
    T = (Q B.W.ambient, Q X, Q B.U) ∧
      ∀ {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]
        (Y : Slot 2 K n) (Z : Slot 2 K k) (M), Y.Map Z M →
        ∀ v, Q Z (castA M *ᵥ v) = castA M *ᵥ Q Y v

/-- The value claim (L19577–82, 19823–30). -/
def Challenge.Values (B : Challenge liberal X m) : Prop :=
  ∀ (i : ℤ) (v w : x → K), w ∈ forced liberal X i m v →
    ∃ T, B.Test T ∧ B.Coherent T ∧ centerCoord (T.target (PowerSeries.C ∘ v)) = w

/-- Separation claims including global one-step availability. -/
class OneSteps : Prop where
  separates (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      (W : Window K) : W.Valid liberal → W.Separates liberal
  generated (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      {n : Type} [DecidableEq n] [Fintype n] (Z : Slot 2 K n) (j : ℤ) :
    Z.GenL liberal (ModuleFlag.jump j) ∧ Z.GenK liberal (ModuleFlag.jump j) ∧
      (ModuleFlag.jump j : ModuleFlag K⸨X⸩ n).sp = ModuleFlag.jump j

/-- The operator and value results; also bare existence of the setup.
For specialization to detectors as in Lemma 8.7 see separate bridge. -/
class Operators : Prop where
  exists_challenge (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      {n : Type} [DecidableEq n] [Fintype n] (Z : Slot 2 K n) (m : ℕ) :
    Nonempty (Challenge liberal Z m)
  claims (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      {n : Type} [DecidableEq n] [Fintype n] {Z : Slot 2 K n} {m : ℕ} (B : Challenge liberal Z m) :
    B.Conclusions ∧ B.Values

/-! Recursions, to ease reading -/

variable (liberal) (S : Set K⟦X⟧) (D : Slot 2 K PairIx) (F : ModuleFlag K⸨X⸩ x)

lemma Available.zero (Y : Slot 2 K x) :
    Available liberal S D 0 Y F ↔ Y.GenL liberal F := by rw [Available]

lemma Available.succ (q : ℕ) (Y : Slot 2 K x) :
    Available liberal S D (q+1) Y F ↔ Y.GenL liberal F ∧
      ∃ Z, D.IsTensor Y Z ∧ Double Y Z ∧
        ∀ a ∈ S, Available liberal S D q Z ((ModuleFlag.graph a).tensor F) := by
  rw [Available]

section
variable {k : Type} [Field k] [CharZero k] {e : Type} (s : Set k⟦X⟧)
  (l : ℤ) (f : ModuleFlag k⸨X⸩ e) (t : Op k e)

lemma Tests.zero : Tests s l 0 f t ↔ Loss l f t := by rw [Tests]

lemma Tests.succ (q : ℕ) :
    Tests s l (q+1) f t ↔ Loss l f t ∧
      ∀ a ∈ s, Tests s l q ((ModuleFlag.graph a).tensor f) (copies t) := by
  rw [Tests]
end

variable {R : Type} [CommRing R] {E : Type} [AddCommGroup E] [Module R E]
  (T : E → E)

lemma differences_nil : differences T ([] : List R) = T := by rw [differences]

lemma differences_cons (a : R) (w) (v) :
    differences T (a :: w) v = differences T w (a • v) - a • differences T w v := by
  rw [differences]

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
