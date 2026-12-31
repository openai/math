module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bud
public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mirror
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Iris arithmetic desk

Raw wires indexed by years. Depths priced relative to a scale common to all
wires; lengths priced also relative to a local wire-dependent economic
size unit, typically a marker factor. Supplies the currency for finite
visibility estimates of Paper 4. Auxiliary structures have deliberately
minimal raw data: scaling sequence and unit sequence need not be positive
until hypotheses; a wire has no chosen gross; cut operations have
**literal** output (not modulo zero) with cost relations modulo zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Filter
open scoped Ac Topology

/-- Arithmetic desk, one Gear per year with unit of depth. -/
structure Desk (I : Type) where
  U : UFrame I
  yr : I → Mirror.Gear
  scale : I → ℝ

variable {I : Type} {d : Desk I}

namespace Desk

variable (d) (i : I)

structure Open : Prop where
  ci : d.U.CI
  on (i : I) : (d.yr i).On
  pos : ∀ᶠ i in d.U.f, 0 < d.scale i
  deep (C : ℝ) : ∀ᶠ i in d.U.f, d.scale i * C ≤ (d.yr i).g.W

abbrev Wire := (i : I) → (d.yr i).N
abbrev g := (d.yr i).g
abbrev c := (d.yr i).g.c

/-- Evaluate a cost with unit of size `u`: divide by size unit times depth unit. -/
def price (u : I → ℝ) (x : I → ℝ) : Bud d.U :=
  Bud.lot d.U fun i => x i / (d.scale i * u i)

abbrev bill := Bud.bill d.U

end Desk


/-- A wire and choice of local unit of size. -/
structure Cord (d : Desk I) where
  wire : d.Wire
  unit : I → ℝ

namespace Cord

variable (X Y Z : Cord d)

abbrev Cut := (i : I) → (d.c i).Cut (X.wire i)
abbrev Arr := (i : I) → Mor (X.wire i) (Y.wire i)

def Pos := ∀ᶠ i in d.U.f, 0 < X.unit i

structure Weighs (r : ℝ) : Prop where
  pos : X.Pos
  gross : Tendsto (fun i => (d.g i).rank (X.wire i) / X.unit i) d.U.f (𝓝 r)

def size (A : X.Cut) := d.price X.unit (fun i => rk (A i))

/-- The expense of a shortfall, measured from a cut to a cut. -/
def loss (A B : X.Cut) := d.price X.unit (fun i => gap (A i) (B i))

def Below (A B : X.Cut) := X.loss A B = 0

def Close (A B : X.Cut) := X.Below A B ∧ X.Below B A

def delay (t : ℝ) (A : X.Cut) : X.Cut :=
  fun i => (tau (d.scale i * t) _).push (A i)

def peel (t : ℝ) (A : X.Cut) : X.Cut :=
  fun i => (tau (d.scale i * t) _).pull (A i)

def slice (t : ℝ) := X.delay t ⊤

def send (f : X.Arr Y) (A : X.Cut) : Y.Cut :=
  fun i => (d.c i).map (f i) (A i)

def pre (f : X.Arr Y) (A : Y.Cut) : X.Cut :=
  fun i => (d.c i).comap (f i) (A i)

instance : Mul (Cord d) where
  mul X Y :=
    ⟨fun i => X.wire i ⊗ₒ Y.wire i, fun i => X.unit i * Y.unit i⟩

def rect (A : X.Cut) (B : Y.Cut) : (X * Y).Cut :=
  fun i => (d.g i).rect (A i) (B i)

def frame (A : X.Cut) : (X * Y).Cut := X.rect Y A ⊤

abbrev swim (D E : Cord d) (f : (X*Y).Arr Z) :
    (X*D*(Y*E)).Arr (Z*(D*E)) :=
  fun i => Palet.swim (f i) (D.wire i) (E.wire i)

end Cord

/-- A valid site fee for the purposes of this arithmetic. -/
structure Fair {S : Type*} (f : S → ℝ) : Prop where
  nonneg : 0 ≤ f
  bounded : ∃ C : ℝ, ∀ x, f x ≤ C

/-- Cut pricing as a function of site fee. No claims outside `Fair`. -/
structure Tariff (S : Type*) (X : Cord d) where
  pay : (S → ℝ) → X.Cut

namespace Tariff

variable {S : Type*} {X : Cord d}

structure Good (p : Tariff S X) : Prop where
  zero : X.Close (p.pay 0) ⊤
  max {f g} (hf : Fair f) (hg : Fair g) :
    X.Close (p.pay (f ⊔ g)) (p.pay f ⊓ p.pay g)
  add {f} (hf : Fair f) (t : ℝ) (ht : 0 ≤ t) :
    X.Close (p.pay (fun x => f x + t)) (X.delay t (p.pay f))


variable {T : Type*} {V Z : Cord d}

/-- Product in the horizontal direction is an asymmetrically scaled
multiplication `X * V → Z`. The left hand input handles literal tariff cuts. -/
def Blends (p : Tariff S X) (q : Tariff S V) (r : Tariff S Z)
    (m : (X * V).Arr Z) : Prop :=
  ∀ ⦃f g⦄, Fair f → Fair g →
    Z.Below ((X*V).send Z m (X.rect V (p.pay f) (q.pay g))) (r.pay (f+g))

structure Battery (D : Cord d) : Prop where
  one : ∀ᶠ i in d.U.f, D.unit i = 1
  rank : ∀ᶠ i in d.U.f, (d.g i).rank (D.wire i) = 1

/-- Cost guarantee fighting even parameters trimmed through a battery. -/
def Wins (p : Tariff S X) (q : Tariff S V) (r : Tariff S Z)
    (m : (X * V).Arr Z) (f g : S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ D E : Cord d, Battery D → Battery E →
      ∀ Q, Q ≤ V.frame E (q.pay g) →
        (V*E).loss (V.frame E (q.pay g)) Q < d.bill δ →
          ∀ A,
            (X*D).loss A (X.frame D (p.pay f)) ≤
            (Z*(D*E)).loss
              ((X*D*(V*E)).send _ (X.swim V Z D E m) ((X*D).rect (V*E) A Q))
              (Z.frame (D*E) (r.pay (f+g))) + d.bill ε


def toll (f : S → ℝ) (g : T → ℝ) (st : S × T) : ℝ := f st.1 + g st.2

def Equalizes (p : Tariff S X) (q : Tariff T V) (r : Tariff (S × T) (X * V)) : Prop :=
  ∀ ⦃f g⦄, Fair f → Fair g →
    (X * V).Close (X.rect V (p.pay f) (q.pay g)) (r.pay (toll f g))

/-- Finite cut operations used for switching satellite markers. -/
inductive Test (S T : Type*)
  | rectangle (f : S → ℝ) (g : T → ℝ)
  | inf (l r : Test S T)
  | sup (l r : Test S T)
  | delay (a : ℝ) (l : Test S T)
  | peel (a : ℝ) (l : Test S T)

def Test.Fits (safe : (T → ℝ) → Prop) : Test S T → Prop
  | .rectangle f g => Fair f ∧ Fair g ∧ (g = 0 ∨ safe g)
  | .inf l r | .sup l r => l.Fits safe ∧ r.Fits safe
  | .delay a l | .peel a l => 0 ≤ a ∧ l.Fits safe

def Test.eval (p : Tariff S X) (q : Tariff T V) : Test S T → (X * V).Cut
  | .rectangle f g => X.rect V (p.pay f) (q.pay g)
  | .inf l r => l.eval p q ⊓ r.eval p q
  | .sup l r => l.eval p q ⊔ r.eval p q
  | .delay a l => (X * V).delay a (l.eval p q)
  | .peel a l => (X * V).peel a (l.eval p q)

/-- Invariance of costs of finite tests under a switch. -/
def Switches (p : Tariff S X) (q : Tariff T V) (u : Tariff T Z)
    (safe : (T → ℝ) → Prop) : Prop :=
  ∀ l r : Test S T, l.Fits safe → r.Fits safe →
    (X * V).loss (l.eval p q) (r.eval p q) =
      (X * Z).loss (l.eval p u) (r.eval p u)

end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
