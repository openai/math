module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Ops
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels

/-!
# Vessels

Grammar for geometric systems.

Each generating cohomology leaf is calibrated to actual degree-one cohomology
(sources in the sense of GeometricFamilies). Also allow Tate objects.
Pass by tensor operations and subquotients (with the realizations) using
`Craft`. In particular this sets up *statements* on realizing arbitrary
stable subquotients by such systems — the grammar itself does not imply the
existence result. A flag indicates whether we impose level on the generators
in this presentation; the resulting objects with level imposed are "vessels".

As previous files in GeometricPeriods, uses this project pervasively; compare especially
MarkedSystems.Presentation (grammar, including Lean patterns reused), GeometricFamilies.Mark
(marking and calibration formulas); also PeriodSystems.
-/

noncomputable section

open Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.GeometricPeriods

open Groups PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

@[expose] public section

namespace Folio

/-! ## Geometric leaves -/

variable {H J : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- A family of flat markings over the different sides. -/
abbrev Ink (H : Hall) (n : Type) (C : Cell (SchFT H.A)) :=
  ∀ i : Side, Marking (turn H i) n C 1

/-- Calibration on a base. Includes all primes, sides, and paths between sides.
On global pages, the period condition uses one common algebraic basis. -/
structure OldUnits (X : Folio H n) {C : Cell (SchFT H.A)} (m : Ink H n C) : Prop where
  rail (p : ℕ) [Fact p.Prime] (i : Side) : (m i).DefinesRail (X.rail' p i)
  tr (p : ℕ) [Fact p.Prime] {i j : Side} (s : (turn H i).Mark) (t : (turn H j).Mark)
      (r : Hop H s t)
      (a : C.Leg ((turn H i).port ((turn H i).loc s)))
      (b : C.Leg ((turn H j).port ((turn H j).loc t))) (u : n) :
    ((rail p i).ready.transportTower p 1 a b r).rat ((m i).et p s a u) =
      ∑ v, (X.tr p s t r).val v u • (m j).et p t b v
  period {P} (h : X.Page (.id H) P) :
    ∃ d : Module.Basis n H.A (C.HN 1),
      ∀ i s, FitsPeriod _ ((m i).b s) d (P i s)

/-- Calibration on a base for some geometric source. -/
def Letter (X : Folio H n) : Prop :=
  ∃ (C : Cell (SchFT H.A)) (m : Ink H n C), Source C ∧ X.OldUnits m

/-- Valid integral folio calibrated on each pullback.
This allows generality: e.g. it does not require the very same choice
of geometric source on all the pullbacks; and does not specify
the lattice by integral cohomology. -/
structure Leaf (X : Folio H n) : Prop where
  valid : X.Valid
  integral : X.Integral
  pulled {J : Hall} (f : Course J H) : (X.pull f).Letter

variable {X : Folio H n}

theorem Leaf.letter (h : X.Leaf) : X.Letter := by
  simpa only [pull_id] using h.pulled (.id H)

theorem Leaf.pull (h : X.Leaf) (f : Course J H) : (X.pull f).Leaf where
  valid := h.valid.pull f
  integral := h.integral.pull f
  pulled g := by rw [← pull_comp]; exact h.pulled _

theorem Leaf.geo (h : X.Leaf) {f : Course J H} {P} (k : X.Page f P)
    (p : ℕ) [Fact p.Prime] (i : Side) :
    (k.panel p i).Geo := by
  obtain ⟨C, m, src, a⟩ := h.pulled f
  obtain ⟨d, hd⟩ := a.period (P := P) k
  refine ⟨C, 1, m i, d, src, ?_⟩
  exact ⟨a.rail p i, hd i⟩

end Folio

namespace Folio

/-! ## Grammar -/

variable {H : Hall}

/-- Broadened basic systems: sums, duals of degree-one geometric leaves,
Tate systems `Q(0)`, `Q(1)`, and zero object. -/
inductive Basic : {n : Type} → [DecidableEq n] → [Fintype n] → Folio H n → Prop where
  | sum {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Folio H m} :
      Basic X → Basic Y → Basic (X.sum Y)
  | dual {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n} :
      X.Leaf → Basic X.dual
  | unit : Basic (unit H)
  | tate : Basic (tate H 1)
  | zero : Basic (zero H)

/-- Tensor grammar starting with geometric leaves and Tate.
When the flag is true we ask level on every one of these generators used. -/
inductive Yarn (e : Bool) : {n : Type} → [DecidableEq n] → [Fintype n] → Folio H n → Prop where
  | leaf {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n} :
      X.Leaf → (e = true → X.Level) → Yarn e X
  | tate (z : ℤ) : (e = true → (tate H z).Level) → Yarn e (tate H z)
  | sum {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Folio H m} :
      Yarn e X → Yarn e Y → Yarn e (X.sum Y)
  | tensor {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Folio H m} :
      Yarn e X → Yarn e Y → Yarn e (X.tensor Y)
  | dual {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n} :
      Yarn e X → Yarn e X.dual

/-- Close `Yarn` under subsystems and quotient systems. -/
inductive Craft (e : Bool) : {n : Type} → [DecidableEq n] → [Fintype n] → Folio H n → Prop where
  | yarn {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n} :
      X.Yarn e → Craft e X
  | mono {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Folio H m} (f : Map X Y) :
      f.Mono → X.Valid → Craft e Y → Craft e X
  | epi {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Folio H m} (f : Map X Y) :
      f.Epi → Y.Valid → Craft e X → Craft e Y

variable {n : Type} [DecidableEq n] [Fintype n]

abbrev PuiseuxBounds (X : Folio H n) := X.Yarn true
abbrev GeometricSystem (X : Folio H n) := X.Craft true

variable {e : Bool} {X : Folio H n}

theorem Yarn.craft (h : X.Yarn e) : X.Craft e := .yarn h

theorem PuiseuxBounds.vessel (h : X.PuiseuxBounds) : X.GeometricSystem := h.craft

theorem Yarn.valid [Tin] (h : X.Yarn e) : X.Valid := by
  induction h with
  | leaf h _ => exact h.valid
  | tate z _ => exact valid_powers z
  | sum _ _ h k => exact h.sum k
  | tensor _ _ h k => exact h.tensor k
  | dual _ h => exact h.dual

theorem Craft.valid [Tin] (h : X.Craft e) : X.Valid := by
  cases h with
  | yarn h => exact h.valid
  | mono _ _ v _ => exact v
  | epi _ _ v _ => exact v

theorem Yarn.integral (h : X.Yarn e) : X.Integral := by
  induction h with
  | leaf h _ => exact h.integral
  | tate z _ => exact integral_powers z
  | sum _ _ h k => exact h.sum k
  | tensor _ _ h k => exact h.tensor k
  | dual _ h => exact h.dual

theorem Yarn.level (h : X.Yarn true) : X.Level := by
  induction h with
  | leaf _ l => exact l rfl
  | tate _ l => exact l rfl
  | sum _ _ h k => exact h.sum k
  | tensor _ _ h k => exact h.tensor k
  | dual _ h => exact h.dual

theorem Basic.pull (h : X.Basic) {J : Hall} (f : Course J H) :
    (X.pull f).Basic := by
  induction h with
  | sum _ _ h k => rw [pull_sum]; exact .sum h k
  | dual h => rw [pull_dual]; exact .dual (h.pull f)
  | unit =>
    simp only [Folio.unit, Folio.tate, pull_powers]
    exact Basic.unit
  | tate =>
    simp only [Folio.tate, pull_powers]
    exact Basic.tate
  | zero =>
    simp only [Folio.zero, pull_powers]
    exact Basic.zero

theorem Yarn.pull (h : X.Yarn e) {J : Hall} (f : Course J H) :
    (X.pull f).Yarn e := by
  induction h with
  | leaf h l => exact .leaf (h.pull f) (fun b => (l b).pull f)
  | tate z l =>
    simp only [Folio.tate, pull_powers]
    refine .tate z fun b => ?_
    simpa only [Folio.tate, pull_powers] using (l b).pull f
  | sum _ _ h k => rw [pull_sum]; exact .sum h k
  | tensor _ _ h k => rw [pull_tensor]; exact .tensor h k
  | dual _ h => rw [pull_dual]; exact .dual h

theorem Craft.pull (h : X.Craft e) {J : Hall} (f : Course J H) :
    (X.pull f).Craft e := by
  induction h with
  | yarn h => exact .yarn (h.pull f)
  | mono g m v _ k => exact .mono (g.pull f) (m.pull f) (v.pull f) k
  | epi g m v _ k => exact .epi (g.pull f) (m.pull f) (v.pull f) k

theorem Yarn.forget (h : X.Yarn e) : X.Yarn false := by
  induction h with
  | leaf h _ => exact .leaf h (by simp)
  | tate z _ => exact .tate z (by simp)
  | sum _ _ h k => exact .sum h k
  | tensor _ _ h k => exact .tensor h k
  | dual _ h => exact .dual h

theorem Craft.forget (h : X.Craft e) : X.Craft false := by
  induction h with
  | yarn h => exact .yarn h.forget
  | mono g m v _ k => exact .mono g m v k
  | epi g m v _ k => exact .epi g m v k

variable (H e)

theorem Yarn.unit : (unit H).Yarn e :=
  .tate 0 fun _ => level_powers_zero

theorem Craft.unit : (unit H).Craft e :=
  (Yarn.unit H e).craft

theorem vessel_unit : (unit H).GeometricSystem := Craft.unit H true

theorem loom_unit : (unit H).PuiseuxBounds := Yarn.unit H true

variable {H e}

theorem loom_tate (h : Harbor H) (z : ℤ) : (tate H z).PuiseuxBounds :=
  .tate z fun _ => h.level_tate z

theorem vessel_tate (h : Harbor H) (z : ℤ) : (tate H z).GeometricSystem :=
  (loom_tate h z).vessel

theorem Leaf.loom (h : X.Leaf) (l : X.Level) : X.PuiseuxBounds :=
  .leaf h fun _ => l

theorem Leaf.craft (h : X.Leaf) : X.Craft false :=
  .yarn (.leaf h (by simp))

end Folio

/-- Basic grammar closure properties. -/
class Yard : Prop extends Tin where
  sum : ∀ {H : Hall} {e : Bool}
    {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n}
    {m : Type} [DecidableEq m] [Fintype m] {Y : Folio H m},
    X.Craft e → Y.Craft e → (X.sum Y).Craft e
  tensor : ∀ {H : Hall} {e : Bool}
    {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n}
    {m : Type} [DecidableEq m] [Fintype m] {Y : Folio H m},
    X.Craft e → Y.Craft e → (X.tensor Y).Craft e
  dual : ∀ {H : Hall} {e : Bool} {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n},
    X.Craft e → X.dual.Craft e
  basic : ∀ {H : Hall} {e : Bool} {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n},
    X.Basic → (e = true → X.Level) → X.Craft e
  integral : ∀ {H : Hall} {e : Bool}
    {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n},
    X.Craft e → X.Integral
  betti : ∀ {H : Hall} {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n},
    X.Integral → ∀ (p : ℕ) [Fact p.Prime] (i : Side),
    (X.rail' p i).BettiIntegral
  level : ∀ {H : Hall} {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n},
    X.GeometricSystem → X.Level

namespace Folio

variable {H J : Hall} {e : Bool}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : Folio H n} {Y : Folio H m}

section

variable [Yard]

theorem Craft.sum (h : X.Craft e) (k : Y.Craft e) :
    (X.sum Y).Craft e := Yard.sum h k

theorem Craft.tensor (h : X.Craft e) (k : Y.Craft e) :
    (X.tensor Y).Craft e := Yard.tensor h k

theorem Craft.dual (h : X.Craft e) : X.dual.Craft e :=
  Yard.dual h

theorem Basic.vessel (h : X.Basic) (l : X.Level) : X.GeometricSystem :=
  Yard.basic h fun _ => l

theorem Basic.craft (h : X.Basic) : X.Craft false :=
  Yard.basic h (by simp)

theorem Craft.integral (h : X.Craft e) : X.Integral :=
  Yard.integral h

theorem Craft.level (h : X.Craft true) : X.Level :=
  Yard.level h

theorem Craft.zero (H : Hall) (e : Bool) : (zero H).Craft e :=
  Yard.basic .zero fun _ => level_powers_zero

theorem vessel_zero (H : Hall) : (zero H).GeometricSystem := Craft.zero H true

theorem Integral.rail'_betti (h : X.Integral) (p : ℕ) [Fact p.Prime] (i : Side) :
    (X.rail' p i).BettiIntegral := Yard.betti h p i

theorem Integral.rail_betti (h : X.Integral) (p : ℕ) [Fact p.Prime] :
    (X.rail p).BettiIntegral := h.rail'_betti p none

end

theorem Integral.rail' (h : X.Integral) (p : ℕ) [Fact p.Prime] (i : Side) :
    (X.rail' p i).Integral := fun _ _ a => h p _ _ a

theorem Integral.rail (h : X.Integral) (p : ℕ) [Fact p.Prime] :
    (X.rail p).Integral := h.rail' p none

end Folio

/-- Panel soundness (see MarkedSystems for definition) for every algebraic frame
of a geometric system. -/
class Sail : Prop where
  sound : ∀ {H : Hall} {e : Bool} {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n},
    X.Craft e → ∀ {i : Side} {P} (h : X.Framed i P) (p : ℕ) [Fact p.Prime],
    (h.panel p).Sound

namespace Folio

variable [Sail] {H : Hall} {e : Bool}
  {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n}

theorem Craft.framed_sound (c : X.Craft e) {i : Side} {P} (h : X.Framed i P)
    (p : ℕ) [Fact p.Prime] :
    (h.panel p).Sound :=
  Sail.sound c h p

theorem Craft.frame_sound (c : X.Craft e) {P} (h : X.Frame P)
    (p : ℕ) [Fact p.Prime] :
    (h.here p).Sound :=
  c.framed_sound h p

theorem Craft.sound [Tin] (c : X.Craft e) : X.Sound :=
  fun {_ f _} h p _ i => (c.pull f).framed_sound (c.valid.framed h i) p

end Folio

/-! ## The wake

Lower-level result interfaces, in particular `Persistence` (generic persistence
on vessels). Use the operations on vessels in particular for persistence of
maps involving the unit and tensor constructions, and on sums of pullbacks.
-/

/-- Persistence of the MT group and Hodge maps from a generic point. -/
class Persistence : Prop where
  mt_eq : ∀ {H : Hall} {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n},
    X.GeometricSystem → ∀ {i : Side} {s : (turn H i).Mark}, GenericAt H i s →
      (X.fiber' i s).mt = X.mt' i
  hodge : ∀ {H : Hall}
    {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n}
    {m : Type} [DecidableEq m] [Fintype m] {Y : Folio H m},
    X.GeometricSystem → Y.GeometricSystem → ∀ {i : Side} {s : (turn H i).Mark}, GenericAt H i s →
      ∀ {B : Matrix m n ℚ},
      (X.fiber' i s).IsHom (Y.fiber' i s) (B.map (algebraMap ℚ ℂ)) →
      X.HodgeAt Y i B

section

variable {H J : Hall} {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : Folio H n} {Y : Folio H m}

theorem Persistence.mt [Persistence] (h : X.GeometricSystem) {s : H.Mark} (g : Generic s) :
    (X.fiber s).mt = X.mt :=
  Persistence.mt_eq h g

theorem Persistence.hodge_here [Persistence] (h : X.GeometricSystem) (k : Y.GeometricSystem)
    {s : H.Mark} (g : Generic s) {B : Matrix m n ℚ}
    (e : (X.fiber s).IsHom (Y.fiber s) (B.map (algebraMap ℚ ℂ))) :
    X.Hodge Y B :=
  Persistence.hodge h k g e

local notation "ml" => GeneralLinearGroup.map
variable (X)

/-- Core consequences, on each embedding. Includes realization of
stable subspaces and of quotients. -/
structure Folio.WaveAt (i : Side) : Prop where
  closed : ZClosed (X.mt' i : Set (GL n ℂ))
  irr : ZIrreducible (X.mt' i : Set (GL n ℂ))
  rat : DefinedOver ℚ (X.mt' i : Set (GL n ℂ))
  arithmetic (p : ℕ) [Fact p.Prime] (ι : ℚ_[p] →+* ℂ) (s : (turn H i).Mark) :
    zSubgroupClosure (Set.range fun a => ml ι (X.tr p s s a)) = X.mt' i
  path (p : ℕ) [Fact p.Prime] (ι : ℚ_[p] →+* ℂ) (s t : (turn H i).Mark) (a) :
    ml ι (X.tr p s t a) ∈ X.mt' i
  shift (s t : (turn H i).Mark) (e) :
    ml (algebraMap ℚ ℂ) (X.shift' i s t e) ∈ X.mt' i
  period {P} (h : X.Framed i P) (σ : ℂ ≃+* ℂ) {s t : (turn H i).Mark}
      (e : Sees H σ.toRingHom s t) :
    P t * ml σ.toRingHom ((P s)⁻¹) ∈ X.mt' i
  sub (D : Submodule ℂ (n → ℂ))
      (d : DefinedOver ℚ (D : Set (n → ℂ))) (h : X.mt' i ≤ glSubStabilizer D) :
    ∃ (k : Type) (_ : DecidableEq k) (_ : Fintype k) (Y : Folio H k) (f : Y.Map X),
      Y.GeometricSystem ∧ f.Mono ∧
        ((f.matrix i).map (algebraMap ℚ ℂ)).mulVecLin.range = D
  quot (D : Submodule ℂ (n → ℂ))
      (d : DefinedOver ℚ (D : Set (n → ℂ))) (h : X.mt' i ≤ glSubStabilizer D) :
    ∃ (k : Type) (_ : DecidableEq k) (_ : Fintype k) (Y : Folio H k) (f : X.Map Y),
      Y.GeometricSystem ∧ f.Epi ∧
        ((f.matrix i).map (algebraMap ℚ ℂ)).mulVecLin.ker = D
  lift {k : Type} [DecidableEq k] [Fintype k] {Y : Folio H k} (v : Y.GeometricSystem)
      {B : Matrix k n ℚ} (h : X.HodgeAt Y i B) :
    ∃ f : X.Map Y, f.matrix i = B

class Air : Prop where
  dense (H : Hall) : Dense {s : H.Mark | Generic s}
  residual (H : Hall) : {s : H.Mark | Generic s} ∈ residual H.Mark

/-- Packet comprising manufacture, soundness, persistence,
arithmetic equality and realization consequences. -/
class Wake : Prop extends Yard, Sail, Persistence, Air where
  wave : ∀ {H : Hall} {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n},
    X.GeometricSystem → ∀ i, X.WaveAt i

variable {X}

namespace Wake

variable [Wake]

theorem closed (h : X.GeometricSystem) : ZClosed (X.mt : Set (GL n ℂ)) :=
  (wave h none).closed

theorem irr (h : X.GeometricSystem) : ZIrreducible (X.mt : Set (GL n ℂ)) :=
  (wave h none).irr

theorem rat (h : X.GeometricSystem) : DefinedOver ℚ (X.mt : Set (GL n ℂ)) :=
  (wave h none).rat

theorem arithmetic (h : X.GeometricSystem) (p : ℕ) [Fact p.Prime] (ι : ℚ_[p] →+* ℂ)
    (s : H.Mark) :
    zSubgroupClosure (Set.range fun a => ml ι ((X.rail p).tr s s a)) = X.mt :=
  (wave h none).arithmetic p ι s

theorem path (h : X.GeometricSystem) (p : ℕ) [Fact p.Prime] (ι : ℚ_[p] →+* ℂ)
    (s t : H.Mark) (a) :
    ml ι ((X.rail p).tr s t a) ∈ X.mt :=
  (wave h none).path p ι s t a

theorem shift (h : X.GeometricSystem) (s t : H.Mark) (e) :
    ml (algebraMap ℚ ℂ) (X.shift s t e) ∈ X.mt :=
  (wave h none).shift s t e

theorem period (v : X.GeometricSystem) {P} (h : X.Frame P) (σ : ℂ ≃+* ℂ)
    {s t : H.Mark} (e : ∀ x, σ (H.eval s x) = H.eval t x) :
    P t * ml σ.toRingHom ((P s)⁻¹) ∈ X.mt :=
  (wave v none).period h σ (RingHom.ext e)

theorem sub (v : X.GeometricSystem) (D : Submodule ℂ (n → ℂ))
    (d : DefinedOver ℚ (D : Set (n → ℂ))) (h : X.mt ≤ glSubStabilizer D) :
    ∃ (k : Type) (_ : DecidableEq k) (_ : Fintype k) (Y : Folio H k) (f : Y.Map X),
      Y.GeometricSystem ∧ f.Mono ∧ (f.β.map (algebraMap ℚ ℂ)).mulVecLin.range = D :=
  (wave v none).sub D d h

theorem quot (v : X.GeometricSystem) (D : Submodule ℂ (n → ℂ))
    (d : DefinedOver ℚ (D : Set (n → ℂ))) (h : X.mt ≤ glSubStabilizer D) :
    ∃ (k : Type) (_ : DecidableEq k) (_ : Fintype k) (Y : Folio H k) (f : X.Map Y),
      Y.GeometricSystem ∧ f.Epi ∧ (f.β.map (algebraMap ℚ ℂ)).mulVecLin.ker = D :=
  (wave v none).quot D d h

theorem realize (x : X.GeometricSystem) (y : Y.GeometricSystem) {B : Matrix m n ℚ}
    (h : X.Hodge Y B) : ∃ f : X.Map Y, f.β = B :=
  (wave x none).lift y h

theorem lift_at_generic (x : X.GeometricSystem) (y : Y.GeometricSystem)
    {s : H.Mark} (g : Generic s) {B : Matrix m n ℚ}
    (h : (X.fiber s).IsHom (Y.fiber s) (B.map (algebraMap ℚ ℂ))) :
    ∃ f : X.Map Y, f.β = B :=
  realize x y (Persistence.hodge_here x y g h)

end Wake

theorem Air.exists_generic [Air] (H : Hall) : ∃ s : H.Mark, Generic s := by
  have : Nonempty H.Mark := ⟨H.zero⟩
  exact (Air.dense H).nonempty

theorem GenericAt.lift {i : Side} {s : (turn J i).Mark}
    (g : GenericAt J i s) (f : Course J H) (d : Function.Injective f.ψ) :
    GenericAt H i (f.lift i s) := by
  rw [GenericAt, see_lift]
  exact fun _ _ e => d (g e)

theorem Generic.lift {s : J.Mark} (g : Generic s)
    (f : Course J H) (d : Function.Injective f.ψ) :
    Generic (f.here.lift s) :=
  GenericAt.lift g f d

/-- Invariance with dominant base change. -/
theorem Persistence.dominant_mt [Persistence] [Air] (x : X.GeometricSystem)
    (f : Course J H) (d : Function.Injective f.ψ) :
    (X.pull f).mt = X.mt := by
  obtain ⟨s, g⟩ := Air.exists_generic J
  rw [← Persistence.mt (x.pull f) g, Folio.pull_fiber]
  exact Persistence.mt x (g.lift f d)

theorem Persistence.dominant_hodge [Persistence] [Air] (x : X.GeometricSystem) (y : Y.GeometricSystem)
    (f : Course J H) (d : Function.Injective f.ψ) (B : Matrix m n ℚ) :
    (X.pull f).Hodge (Y.pull f) B ↔ X.Hodge Y B := by
  refine ⟨fun h => ?_, fun h s => h _⟩
  obtain ⟨s, g⟩ := Air.exists_generic J
  exact Persistence.hodge_here x y (g.lift f d) (h s)

theorem Wake.dominant_map [Wake] (x : X.GeometricSystem) (y : Y.GeometricSystem)
    (f : Course J H) (d : Function.Injective f.ψ) :
    Function.Bijective (fun g : X.Map Y => g.pull f) := by
  constructor
  · intro g h e
    have e' := congrArg Folio.Map.β e
    exact Folio.Map.eq_of_beta e'
  · intro h
    obtain ⟨g, e⟩ := Wake.realize x y ((Persistence.dominant_hodge x y f d _).mp h.hodge)
    exact ⟨g, Folio.Map.eq_of_beta e⟩

end

/-! ## Taking level
As needed take finite étale covers, with source geometrically integral
over a possibly enlarged number field. The attainments can be iterated.
-/

variable {H J K : Hall}

/-- A finite étale covering between models; include dominance and
generic-point compatibility here. -/
structure Course.Berth (f : Course J H) : Prop where
  finite : f.ψ.Finite
  etale : f.ψ.Etale
  dom : Function.Injective f.ψ
  generic_iff (s : J.Mark) : Generic s ↔ Generic (f.here.lift s)

theorem Course.Berth.comp {f : Course J H} {g : Course K J}
    (h : f.Berth) (k : g.Berth) : (f.comp g).Berth where
  finite := k.finite.comp h.finite
  etale := RingHom.Etale.stableUnderComposition _ _ h.etale k.etale
  dom := fun _ _ e => h.dom (k.dom e)
  generic_iff s := (k.generic_iff s).trans (h.generic_iff _)

class Pier : Prop where
  attain : ∀ {H : Hall} {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n},
    X.Valid → X.Integral → ∀ s : H.Mark,
      ∃ (J : Hall) (f : Course J H) (t : J.Mark), f.Berth ∧ f.here.lift t = s ∧ (X.pull f).Level

namespace Folio

variable [Pier]

theorem attain_harbor (s : H.Mark) :
    ∃ (J : Hall) (f : Course J H) (t : J.Mark), f.Berth ∧ f.here.lift t = s ∧ Harbor J := by
  obtain ⟨J, f, t, h, e, a⟩ := Pier.attain (X := tate H 1)
    (valid_powers 1) (integral_powers 1) s
  refine ⟨J, f, t, h, e, ?_⟩
  simpa only [Harbor, tate, pull_powers] using a

variable {e : Bool} {n : Type} [DecidableEq n] [Fintype n] {X : Folio H n}

theorem Yarn.attain_via (h : X.Yarn e) (f : Course J H) (s : J.Mark) :
    ∃ (K : Hall) (g : Course K J) (t : K.Mark), g.Berth ∧ g.here.lift t = s ∧
      (X.pull (f.comp g)).PuiseuxBounds := by
  induction h generalizing J with
  | leaf h _ =>
    obtain ⟨K, g, t, b, e, l⟩ := Pier.attain (h.valid.pull f) (h.integral.pull f) s
    rw [← pull_comp] at l
    exact ⟨K, g, t, b, e, (h.pull _).loom l⟩
  | tate z _ =>
    obtain ⟨K, g, t, b, e, h⟩ := attain_harbor s
    refine ⟨K, g, t, b, e, ?_⟩
    simp only [Folio.tate, pull_powers]
    exact loom_tate h z
  | sum _ _ h k =>
    obtain ⟨K, g, t, b, rfl, l⟩ := h f s
    obtain ⟨L, r, u, c, rfl, m⟩ := k (f.comp g) t
    have w := l.pull r
    rw [← pull_comp] at w
    refine ⟨L, g.comp r, u, b.comp c, rfl, ?_⟩
    rw [← Course.comp_assoc, pull_sum]
    exact .sum w m
  | tensor _ _ h k =>
    obtain ⟨K, g, t, b, rfl, l⟩ := h f s
    obtain ⟨L, r, u, c, rfl, m⟩ := k (f.comp g) t
    have w := l.pull r
    rw [← pull_comp] at w
    refine ⟨L, g.comp r, u, b.comp c, rfl, ?_⟩
    rw [← Course.comp_assoc, pull_tensor]
    exact .tensor w m
  | dual _ h =>
    obtain ⟨K, g, t, b, e, l⟩ := h f s
    refine ⟨K, g, t, b, e, ?_⟩
    rw [pull_dual]
    exact .dual l

theorem Craft.attain (h : X.Craft e) (s : H.Mark) :
    ∃ (J : Hall) (f : Course J H) (t : J.Mark), f.Berth ∧ f.here.lift t = s ∧
      (X.pull f).GeometricSystem := by
  induction h with
  | yarn h =>
    obtain ⟨J, f, t, b, e, l⟩ := h.attain_via (.id H) s
    rw [Course.id_comp] at l
    exact ⟨J, f, t, b, e, l.vessel⟩
  | mono g m v _ h =>
    obtain ⟨J, f, t, b, e, w⟩ := h
    exact ⟨J, f, t, b, e, .mono (g.pull f) (m.pull f) (v.pull f) w⟩
  | epi g m v _ h =>
    obtain ⟨J, f, t, b, e, w⟩ := h
    exact ⟨J, f, t, b, e, .epi (g.pull f) (m.pull f) (v.pull f) w⟩

theorem Craft.attain_both (h : X.Craft e) (s : H.Mark) :
    ∃ (J : Hall) (f : Course J H) (t : J.Mark), f.Berth ∧ f.here.lift t = s ∧
      (X.pull f).GeometricSystem ∧ Harbor J := by
  obtain ⟨J, f, t, b, rfl, a⟩ := attain_harbor s
  obtain ⟨K, g, u, c, rfl, v⟩ := (h.pull f).attain t
  rw [← pull_comp] at v
  exact ⟨K, f.comp g, u, b.comp c, rfl, v, a.pull g⟩

end Folio

end

end OAI.NumberTheory.Transcendence.GeometricPeriods
