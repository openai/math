module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.SubspaceAndDescent
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Gauge
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.ColumnSpaces

/-!
# Polarization — graded polarizations in variation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open AlgebraicGeometry Cell MumfordTate GaussManin RSys Module
variable {d : ℕ} {F : Family qbar d} {n : Type} [DecidableEq n] [Fintype n]

/-- A possible fiber: comparison and MHS in rational Betti basis,
de Rham frame from `e`. Includes a constant Tate twist `a`. -/
def Fiber (e : F.Frame n) (a : ℤ) (ρ : F.R →+* ℂ) (A : Sky n) : Prop :=
  ∃ (Y : SchFT ℂ) (c : SFT.Cart (Sp.map ρ) Y F.space)
    (r : (Cell.single Y).Frames (RingHom.id _) d n),
    (∀ i, F.spD c (e i) = r.d i) ∧ sky r a = A

/-- Fiber with Betti basis given by probe. -/
def ProbeFiber (e : F.Frame n) (a : ℤ) {σ U} (p : F.Probe σ U)
    (b : Basis n ℚ p.Total) (z : U) (A : Sky n) : Prop :=
  ∃ (Y : SchFT ℂ) (c : SFT.Cart (Sp.map (p.eval z)) Y F.space)
    (r : (Cell.single Y).Frames (RingHom.id _) d n),
    (∀ i, F.spD c (e i) = r.d i) ∧ (∀ i, p.res z c (b i) = r.b i) ∧ sky r a = A

abbrev weight (A : Sky n) (w : ℤ) : Sub n :=
  glSub A.P (A.W id w)

abbrev filtration (A : Sky n) (p : ℤ) : Sub n :=
  glSub A.P (A.F id p)

def sectionMem (e : F.Frame n) (S : Stripe F.R n) (x : F.DR) : Prop :=
  e.equivFun x ∈ S.inc.mulVecLin.range

def pairing (e : F.Frame n) (β : Matrix n n F.R) (x y : F.DR) : F.R :=
  e.equivFun x ⬝ᵥ β *ᵥ e.equivFun y

/-- Polarization at one fiber. On Betti in weight w:
rational form about `B`; see `Form` (Lag.lean).
Matches the de Rham form `b`. -/
def Polar (A : Sky n) (w : ℤ) (b : Matrix n n ℂ) (B : Matrix n n ℚ) : Prop :=
  let q := B.map (algebraMap ℚ ℂ)
  Form w (A.W id (w-1)) (A.W id w) A.T q ∧
  ∀ x ∈ A.W id w, ∀ y ∈ A.W id w,
    A.P.val *ᵥ x ⬝ᵥ b *ᵥ (A.P.val *ᵥ y) =
      (lamp w).val * (x ⬝ᵥ q *ᵥ y)

/-- A weight step and a polarization at this step,
over the base. -/
structure Graded (op : AddMonoid.End F.DR) (e : F.Frame n)
    (a w : ℤ) (S : Stripe F.R n) (β : Matrix n n F.R) : Prop where
  val (ρ A) : Fiber e a ρ A →
    S.val ρ = weight A w ∧ ∃ B, Polar A w (β.map ρ) B
  flat (x) : sectionMem e S x → sectionMem e S (op x)
  connection (D : Derivation qbar F.R F.R) :
    D F.u = 1 →
    ∀ x y, sectionMem e S x → sectionMem e S y →
      D (pairing e β x y) = pairing e β (op x) y + pairing e β x (op y)
  constant {σ U} (ho : IsOpen U) (hc : IsConnected U)
      (p : F.Probe σ U) (hs : p.Stable)
      (chart : ∃ P L, p.Charts e P L) (b : Basis n ℚ p.Total) :
    ∃ B, ∀ z A, ProbeFiber e a p b z A → Polar A w (β.map (p.eval z)) B

/-- Algebraic W∩F and graded polarizations. -/
structure Colored (op : AddMonoid.End F.DR) (e : F.Frame n) (a : ℤ) : Prop where
  mhs (ρ A) : Fiber e a ρ A → A.IsMHS id
  filt (p) : ∃ S : Stripe F.R n, ∀ ρ A, Fiber e a ρ A →
    S.val ρ = filtration A p
  both (w p) : ∃ S : Stripe F.R n, ∀ ρ A, Fiber e a ρ A →
    S.val ρ = weight A w ⊓ filtration A p
  graded (w) : ∃ S β, Graded op e a w S β

/-- Polarizations for the variations of §2. See AColor. -/
def Claim : Prop :=
  ∀ {d} (F : Family qbar d) (op : AddMonoid.End F.DR),
    (Joint.Varies F op ∨ F.Verified op) →
      ∀ {n : Type} [DecidableEq n] [Fintype n] (e : F.Frame n) (a : ℤ),
        Colored op e a

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
