module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Legacy

/-!
# Station-level packet choir

Song premise. At a station, each bank request for calibration
and cost tags can be fulfilled. Tests in a geometry family share sticker
units; the corresponding packet envelopes and charges are yearly-scaled.

Used via fee pressure and
the Singer arena to the bank frame prior to jet/dust assembly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open CategoryTheory.Langlands

open Filter Set
open scoped _root_.Topology

set_option autoImplicit false

open FieldSetup MGL Glass

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {Z : Finset ℕ} {n : Type}
  {U : UFrame I} {r : Station I l y}

/-- Bank words and splittings at a station. -/
structure Troupe (r : Station I l y) (U : UFrame I) (n : Type) where
  X : n → Badges
  Y : n → Badges
  G : Badges
  vx (i) : r.Valid U (X i)
  vy (i) : r.Valid U (Y i)
  vz : r.Valid U G
  cat (i) : CatWords (X i) (Y i) G

variable (h : Troupe r U n)

abbrev Troupe.left (j) := Role.plain (h.vx j)
abbrev Troupe.right (j) := Role.plain (h.vy j)
abbrev Troupe.parent := Role.plain h.vz

structure Troupe.Booked (N : Stand r.v Z) : Prop where
  x (j) : (h.left j).Stall N
  y' (j) : (h.right j).Stall N
  z : h.parent.Stall N

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  (a : Audio f C P v)

def page (X : Role U r) (N : Stand r.v Z) (z : ℝ)
    (q : Tint) (x : S.Pegboard Z → ℝ) (b : ℝ) :=
  (X.board a N q (z • x) b).val

def part (X : Role U r) (N : Stand r.v Z) (z : ℝ)
    (e : (Z → ℝ) → Tint) (P₀ : Pkt Z S.clock.Osc)
    (S₀ : Stencil (S.Pegboard Z)) (x : S.Pegboard Z → ℝ)
    (b w : ℝ) (t : Slack Tint) :
    Voice U C Z where
  obj := (X.aerial a).bus v
  sound := (X.aerial a).sound v
  cues := S₀.cues (page a X N z) e t x b w
  unit := (X.aerial a).unit
  amount := X.rate * P₀.size

def Troupe.band (N : Stand r.v Z) (z : ℝ)
    (e f' : n → (Z → ℝ) → Tint) (P₁ P₂ : Pkt Z S.clock.Osc)
    (S₁ S₂ : Stencil (S.Pegboard Z))
    (x : S.Pegboard Z → ℝ) (b c w : ℝ) (t : Slack Tint) :
    Band U C n Z where
  b i := ⟨v.width i * w, v.width i * b, v.width i * c⟩
  X j := part a (h.left j) N z (e j) P₁ S₁ x b w t
  Y j := part a (h.right j) N z (f' j) P₂ S₂ x c w t
  Z := part a h.parent N z 0 P₁ default x (b+c) w t
  send j i := prefArrow (v.W i) (((a.counter r).split (h.cat j)).send i)

def Troupe.Rehearsed [Fintype n] (Z : Finset ℕ) :=
  ∃ e f' : n → (Z → ℝ) → Tint,
    (∀ j, Tuned (h.left j).factor (e j)) ∧
    (∀ j, Tuned (h.right j).factor (f' j)) ∧
    ∀ (P₁ P₂ : Pkt Z S.clock.Osc) (Q : Program Z) (B : ℝ), 0 < B →
      ∃ S₁ S₂ air, P₁.Fits S₁ ∧ P₂.Fits S₂ ∧
        ∃ m ∈ Icc 1 (1+Q.ε),
          ∀ x b c w, b ≤ B → c ≤ B →
            Air.Clear air univ x b w → Air.Clear air univ x c w →
              ∃ t, ∀ z : ℝ, 0 < z →
                ∃ coins, ∀ N : Stand r.v Z, h.Booked N →
                  Air.Clear air N.cone x b w → Air.Clear air N.cone x c w →
                  (h.band a N z e f' P₁ P₂ S₁ S₂ x b c w t).Sings
                    (Fintype.card S.clock.Osc) Q coins
                    (m * (N.area / z ^ Fintype.card (S.Pegboard Z)))

variable (r)

/-- Stage choir commitment. For a frame bank all roles may be taken plain;
the cues/slack can be shared across stands. -/
structure Choir : Prop where
  bank {n : Type} [Fintype n] [Nonempty n] {Z} (h : Troupe r U n) :
    (∃ N : Stand r.v Z, h.Booked N) →
    0 < Fintype.card (S.Pegboard Z) →
    (∀ i, BoxOffice.Dominates r U Z (h.X i) h.G) →
    (BoxOffice.Diverse r U Z h.Y ∨ Subsingleton n) →
    h.Rehearsed a Z

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
