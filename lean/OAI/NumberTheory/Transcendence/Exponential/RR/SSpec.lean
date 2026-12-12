module

public import OAI.NumberTheory.Transcendence.Exponential.RR.Output
public import OAI.NumberTheory.Transcendence.Curves.Localization.Defs
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import OAI.NumberTheory.Transcendence.Shared.TateAlgebra


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox Arith Filter PowerSeries
open Real (exp log)
open scoped Kronecker

variable {V H W U : Type}

/-- Local factorization data. The factorization identity will only be needed
over ℂ (see `Extension.diagonal`). -/
structure Port (V H : Type) (k : Type*) [CommRing k] where
  a : Matrix V H (PowerSeries k)
  b : Matrix H V (PowerSeries k)
  d : PowerSeries k

def Port.map {k k' : Type*} [CommRing k] [CommRing k'] (F : Port V H k) (σ : k →+* k') :
    Port V H k' where
  a := F.a.map (PowerSeries.map σ)
  b := F.b.map (PowerSeries.map σ)
  d := PowerSeries.map σ F.d

def Width (V : Type) (P : ℝ) : Prop :=
  Nat.card V ≤ exp P

def Bounded {ι : Type} (P R : ℝ) (c : ℕ) (f : ι → PowerSeries qbar) : Prop :=
  ∀ n : ℕ, ∃ w : Emb qbar → ℝ,
    Emb.Budget w ((P + n) * R^c) ∧ (∀ v, w v ≤ (P + n) * R^c) ∧
    ∀ v i j, j ≤ n → v.abv (coeff j (f i)) ≤ exp (w v)

/-- Arithmetic conditions; only the two-variable product has to be defined
over `K`. -/
structure Light [Fintype H] (K : Subfield qbar) (P R : ℝ) (c : ℕ)
    (F : Port V H qbar) : Prop where
  field_mem (i j : V) (m n : ℕ) :
    ∑ h, coeff m (F.a i h) * coeff n (F.b h j) ∈ K
  a : Bounded P R c (fun p : _ × _ => F.a p.1 p.2)
  b : Bounded P R c (fun p : _ × _ => F.b p.1 p.2)

/-- The reciprocal condition; only needed at the original center. -/
def Prepared (K : Subfield qbar) (P R : ℝ) (c : ℕ) (d : PowerSeries qbar) : Prop :=
  ∃ f : PowerSeries qbar, d * f = 1 ∧ (∀ i, coeff i f ∈ K) ∧
    Bounded P R c (fun _ : Unit => f)

/-! ## Analytic conditions -/

open Curves Kernel

/-- Fixed path geometry and block index. -/
structure Scene where
  A : Finset ℂ
  x : Curves.U A
  weight : πpath x x → ℝ
  Block : Type
  [ft : Fintype Block]
  [de : DecidableEq Block]
  first : Block

attribute [instance] Scene.ft Scene.de

/-- Continuation of the first factor in a scene. The rows are extended in
blocks. Initial expansions given by `A`; to continue a row, concatenate paths.
The first block is `F.a`. -/
structure Extension [Fintype V] [DecidableEq V] [Fintype H]
    (P : ℝ) (s : Scene) (F : Port V H ℂ) where
  A : Matrix (V × s.Block) H (PowerSeries ℂ)
  top (i h) : A (i, s.first) h = F.a i h
  diagonal (i j) :
    (A * F.b) i j = if i = (j, s.first) then F.d else 0
  val {y : Curves.U s.A} (p : πpath s.x y) : Matrix (V × s.Block) H ℂ
  analytic {y} (p : πpath s.x y) (i h) :
    AnalyticAt ℂ (fun z => val (p.trans (direct y (toU s.A z))) i h) (y : ℂ)
  jet (i h) : taylorSeries s.x (fun z => val (direct s.x (toU s.A z)) i h) = A i h
  growth {t : ℝ} (ht : 0 ≤ t) {n : ℕ} {y} {p : πpath s.x y} (hp : Short (exp t) n p) :
    MatSmall (P + Real.sqrt (√P) * (t + n)) (val p)
  g (γ : πpath s.x s.x) : Matrix (V × s.Block) (V × s.Block) ℂ
  transition (γ) {y} (p : πpath s.x y) :
    val (γ.trans p) = g γ * val p

variable [Fintype V] [DecidableEq V] [Fintype H]

def Extension.target {P : ℝ} {s : Scene} {F : Port V H ℂ} (e : Extension P s F)
    (γ : πpath s.x s.x) : Matrix V V ℂ :=
  (e.g γ).submatrix (fun i => (i, s.first)) (fun j => (j, s.first))

structure LightArch (P R : ℝ) (c : ℕ) (F : Port V H ℂ) : Prop where
  a (i h) (n : ℕ) : ‖coeff n (F.a i h)‖ ≤ exp ((P + n) * R^c)
  b (h i) (n : ℕ) : ‖coeff n (F.b h i)‖ ≤ exp ((P + n) * R^c)

/-- Sufficient analytic condition for sensitivity. Here the cheap model
has its own extension; it controls the monodromy up to low rank. -/
def Comparison [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (P R : ℝ) (c : ℕ) (s : Scene) (F : Port V H ℂ)
    (C : Coord (W × U) V ℂ) (τ : ℝ) : Prop :=
  ∃ (H₀ : Type) (_ : Fintype H₀) (F₀ : Port U H₀ ℂ)
      (e₀ : Extension P s F₀) (e : Extension P s F),
    Width H₀ P ∧ LightArch P R c F₀ ∧ F₀.d = F.d ∧
    (∀ γ i, ∃ j, ∀ k, e₀.g γ i k = if k = j then 1 else 0) ∧
    ∀ γ, ((C.mat ⊗ₖ 1) * e.g γ * (C.inv ⊗ₖ 1) - amplify W (e₀.g γ)).rank ≤
      τ * s.weight γ * Fintype.card V

/-- Shift certificate for the family supplement.
The first port is obtained from the second by translating the center by δ
inside the residue disk, and changing coordinates by `T`. -/
def Shift {k : Type} [NormedField k] [IsUltrametricDist k] [CompleteSpace k]
    (P ε : ℝ) (δ : k) (F G : Port V H k) (T : Coord V V k) : Prop :=
  letI : Fact (0 < exp (-ε)) := ⟨Real.exp_pos _⟩
  ‖δ‖ ≤ exp (-100*ε) ∧ T.Small P ∧
  ∃ (h : ‖δ‖ ≤ exp (-ε))
    (a : Matrix V H (Tate k (exp (-ε)))) (b : Matrix H V (Tate k (exp (-ε)))),
    MatSmall P a ∧ MatSmall P b ∧
    G.a = a.map Tate.forget ∧ G.b = b.map Tate.forget ∧
    F.a = T.mat.map C * (a.map (Tate.translate h)).map Tate.forget ∧
    F.b = (b.map (Tate.translate h)).map Tate.forget * T.inv.map C

/-- Instruction also supporting shifts to any admissible second port. -/
def Shiftable (menu : Set Scene) (Δ : qbar) (ε : ℝ) (K : Subfield qbar)
    (P R : ℝ) (c c' : ℕ) (F : Port V H qbar)
    {L : ℕ} (I : Gate V L qbar) : Prop :=
  ∀ (K' : Subfield qbar), K ≤ K' → Δ ∈ K' →
    ∀ G : Port V H qbar, Light K' P R c G →
    ∀ Q : ℝ, L ≤ Q →
    ∀ {ι : Type} [Fintype ι] (d : ℕ) (M : Model V ι), M.Light K' P d →
    ∃ I' : Gate V L (MvPolynomial ι qbar),
      PolySize K' (2*d) (Q * R^c') I' ∧
      (∀ {p : ℕ} [Fact p.Prime] (σ : qbar →+* ℂ_[p]) x T, M.Represents σ x T →
        Shift P ε (σ Δ) (F.map σ) (G.map σ) T →
        MatSmall (-Q) (I'.map (MvPolynomial.eval₂Hom σ x) - I.map σ)) ∧
      ∀ s ∈ menu, ∀ (σ : qbar →+* ℂ) x, (∀ i, ‖x i‖ ≤ exp (√P)) →
        ∀ T, M.Represents σ x T →
        ∀ {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
          (C : Coord (W × U) V ℂ), C.Small P → ∀ τ, 0 ≤ τ →
          Comparison P R c s (G.map σ) (C.comp T) τ →
            Sensitive P R c' Q (I'.map (MvPolynomial.eval₂Hom σ x)) C τ

/-! ## Engine -/

/-- Uniform criterion for making the instruction, with sensitivity
and family conclusions wherever appropriate analytic data are available.
No upper bounds on the precision parameters. -/
def Engine : Prop :=
  ∀ (special : Scene) (γ : πpath special.x special.x),
    ∀ (menu : Set Scene), menu.Finite →
    ∀ (Δ : qbar) (ε : ℝ), 0 < ε →
    ∀ c : ℕ, ∀ᶠ c' : ℕ in atTop, ∀ᶠ P : ℝ in atTop,
    ∀ (R : ℝ), 2 ≤ R →
    ∀ (σ₀ : qbar →+* ℂ) (i : qbar), σ₀ i = Complex.I →
    ∀ (K : Subfield qbar), i ∈ K →
    ∀ {V H : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype H],
      Width V P → Width H P →
    ∀ (F : Port V H qbar), Light K P R c F → Prepared K P R c F.d →
    ∀ (e : Extension P special (F.map σ₀)),
    ∀ L : ℕ, P ≤ L →
    ∃ I : Gate V L qbar,
      Instruction K σ₀ (e.target γ) R c' I ∧
      (∀ s ∈ menu, ∀ (σ : qbar →+* ℂ)
          {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
          (C : Coord (W × U) V ℂ), C.Small P → ∀ τ, 0 ≤ τ →
          Comparison P R c s (F.map σ) C τ →
            Sensitive P R c' L (I.map σ) C τ) ∧
      Shiftable menu Δ ε K P R c c' F I

end OAI.NumberTheory.Transcendence.Exponential.RR.S
