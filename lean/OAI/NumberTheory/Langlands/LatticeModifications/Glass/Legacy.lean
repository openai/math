module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.LucentLight
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum
public import OAI.NumberTheory.Langlands.LatticeModifications.License

/-!
# Geometry obligations for years

`Ear`, `Calibrator`, `FrameVow`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open Crystal Lucent

def Ear (r : Station I l y) (b : Audio f C P v) : Prop :=
  ∀ {Z} {X : Role U r} {B : Stand r.v Z}, X.Stall B →
  ∀ k s z, z ∈ B.cone → ∀ radius, (∀ i, 0 < radius i) →
  ∀ h, X.Sold b s (B.arrived r X.A k v.width z radius) h (X.board b B s z h)

def Calibrator (r : Station I l y) (b : Audio f C P v) : Prop :=
  ∀ {k} {X : Role U r} {B : Stand r.v {k}}, X.Stall B →
    X.d.Valid r U X.A →
    ∀ K, GoodCone K → K ⊆ B.cone → (∀ x ∈ K, x + 1 ∈ K) → ∀ t : ℕ → X.d.Tape X.A,
    Calibrated v K X.factor (fun n => (X.loop (t n)).aerial b)
      (fun n => (X.loop (t n)).board b B) (X.rate * B.area)

variable (b : Audio f C P v)
  (E : Era r.v Z J) (V : UFrame J)

def Role.pages (X : Role U r) :
    (ordinary V E.depot v (X.aerial b)).Shelf (S.Pegboard Z) Tint :=
  fun j c s z => X.board b ((E.batch j).stand c) s (E.R j • z)

structure Role.Scorecard (X : Role U r) (ω : ℝ) where
  stalls : ∀ᶠ j in V.f, ∀ c, X.Stall ((E.batch j).stand c)
  tidy : ∀ᶠ j in V.f, ∀ c, Tidy (wing E.cone) X.factor (X.pages b E V j c)
  chart : Lucent.Chart (S.Pegboard Z) Tint (ordinary V E.depot v (X.aerial b)).packed
  clear : ClearChart E.cone X.factor chart (X.rate * ω)
  binds : (ordinary V E.depot v (X.aerial b)).Binds (wing E.cone) (X.pages b E V) chart

variable {b E V}

def Role.Scorecard.estate {X : Role U r} {ω} (s : X.Scorecard b E V ω) :
    Estate C V E.depot v E.cone Tint where
  air := X.aerial b
  factor := X.factor
  nonneg t := (X.factor_pos t).le
  base := by simp [Role.factor]
  coeff := X.rate * ω
  chart := s.chart
  clear := s.clear
  pages := X.pages b E V
  tidy := s.tidy
  binds := s.binds

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

def FrameVow (r : Station I l y) (b : Audio f C P v) (T : Tuning) : Prop :=
  ∀ {Z} {J : Type} (E : Era r.v Z J) {V : UFrame J} {ω z},
    E.Framed V ω → Tendsto E.R V.f atTop → z ∈ wing E.cone →
    ∃ Q, ∀ {n : Type} [Fintype n] [Nonempty n]
      {A B : n → Badges} {G} {a : ∀ i, r.Valid U (A i)} {b' : ∀ i, r.Valid U (B i)}
      {g : r.Valid U G} (x : ∀ i, (Role.plain (a i)).Scorecard b E V ω)
      (y : ∀ i, (Role.plain (b' i)).Scorecard b E V ω)
      (w : (Role.plain g).Scorecard b E V ω)
      (h : ∀ i, CatWords (A i) (B i) G),
      (∀ i, BoxOffice.Dominates r U Z (A i) G) →
      (BoxOffice.Diverse r U Z B ∨ Subsingleton n) →
      ∀ t ∈ T.list (Fintype.card (S.Pegboard Z)),
        Frame z Q t (fun i => (x i).estate) (fun i => (y i).estate) w.estate
          (fun i => (b.counter r).split (h i))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
