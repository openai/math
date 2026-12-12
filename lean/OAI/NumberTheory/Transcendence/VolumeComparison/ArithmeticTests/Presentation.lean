module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.PivotFormula
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Basic
public import OAI.Analysis.MatrixNorm.BlockDiagonal

/-!
# The presentations themselves

Toward *Arithmetic estimates* row formulas §§H9,13. With `LatticeExpression` syntax
each column will correspond to one leaf occurrence;
positions, pivots, etc. explicitly given by `ScalarPivot`. Here
we further describe the presentations at any finite stage,
and what it means for them to work:

* `paper`, `rows`, `tablet`: the PP recipe (parametrized
  by column matrices and posts).
* `Rudder`: a static specification; scalar pivot operations;
  full rows; glue prescriptions at the level of solutions.
* `Change`: total operation to which we will apply the
  generator price formula, and its determinant.

All presentations as in `TensorArrays`. Flags use a particular full
tagging `dabs`, based on `VolumeComparison.Test` and `TensorArrays.Stamp.exists_allAt`.
Credits also as in `ScalarPivot`, `TensorArrays.Basic`, and other files here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScalarPivot

open OAI.NumberTheory.Transcendence.Schanuel Presentation PeriodBounds TensorArrays Tensor Matrix

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  (k : ScalarPivot) (L : Layout ℝ X)

/-! ### Variables and tags -/

@[implicit_reducible]
def paper : Clay where
  I := k.C
  V _ := X
  g _ := Gen.pulse L

/-- Full tags; same coordinates and ordering as in the Test. -/
@[implicit_reducible]
def dabs : (k.paper L).Ink where
  portLayout := bands (modem L) (modem L).sites k.C
  ink c x := ((fun _ => c), x)
  loc _ := by intro _ _ _ h; exact ⟨fun _ _ => rfl, h⟩
  inj := by
    rintro ⟨c,x⟩ ⟨c',x'⟩ h
    have hc : c = c' := congrFun (congrArg Prod.fst h) ⟨_, (modem L).zero_mem_sites⟩
    subst c'
    exact congrArg (Sigma.mk c) (congrArg Prod.snd h)

/-! ### PP recipe -/

/-- Actual block rows of a linear presentation.
`col` usually includes scoring and gate.
Variable tuples have index set `k.C` of vector variables.
We use `Sigma` instead of `Prod` to match `Clay.Var`.
Equation rows, and stack in a convenient order. -/
def rows (post col : k.C → Matrix X X ℂ) (b : Bool) :
    Matrix (k.Row b × X) (Σ _ : k.C, X) ℂ :=
  .of fun i c => (k.skin post b i.1 c.1 * col c.1) i.2 c.2

/-- Raw solutions `(v, y)`. -/
def Sol (post col : k.C → Matrix X X ℂ)
    (v : (Σ _ : k.C, X) → ℂ) (y : X → ℂ) : Prop :=
  k.rows post col false *ᵥ v = 0 ∧
    ∀ x, (k.rows post col true *ᵥ v) (none, x) = y x

def shuffle : ((k.Q × X) ⊕ X) ≃ (k.Row true × X) where
  toFun := Sum.elim (fun p => (some p.1, p.2)) (fun x => (none, x))
  invFun := fun p => Option.elim p.1 (.inr p.2) (fun q => .inl (q, p.2))
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨(_|_),_⟩ <;> rfl

/-- Independence of equations with prescribed output on kernel. -/
def FullRank (post col : k.C → Matrix X X ℂ) : Prop :=
  Surj (k.rows post col true)

@[implicit_reducible]
def tablet (post col : k.C → Matrix X X ℂ) (g : k.FullRank post col) :
    Tablet X where
  clay := k.paper L
  K := k.Q × X
  rs := (k.rows post col true).submatrix k.shuffle id
  surj := Surj.rows g k.shuffle.injective

lemma tablet_sol (post col : k.C → Matrix X X ℂ) (g : k.FullRank post col) (v y) :
    (k.tablet L post col g).Sol v y ↔ k.Sol post col v y := by
  rw [Tablet.sol_iff]
  exact and_congr Iff.rfl (funext_iff ..)

/-! ### Reduction -/

open scoped Kronecker

/-- Scalar operation to clear the minor. -/
def oar : (b : Bool) → Matrix (k.Row b) (k.Row b) ℂ
  | false => 1
  | true => 1 - vecMulVec
      (fun i : k.Row true => Option.elim i (0 : ℂ) fun q => k.eqn q k.anchor)
      (Pi.single none 1 : k.Row true → ℂ)

def reach (g : k.C → GL X ℂ) (b : Bool) :=
  OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun i => ((g (k.mark b i))⁻¹).val) *
    (k.oar b ⊗ₖ (1 : Matrix X X ℂ))

/-- Complete operation, determinant, resulting blocks.
Note that `block` itself uses the gate inverse on each pivot. -/
structure Change (post : k.C → Matrix X X ℂ) (g : k.C → GL X ℂ) (b : Bool) : Prop where
  det : (k.reach g b).det = ∏ i, ((g (k.mark b i)).val.det)⁻¹
  apply (w : k.C → ℂ) (i : k.Row b × X) (c : Σ _ : k.C, X) :
    (k.reach g b * k.rows post (fun c => w c • (g c).val) b) i c =
      w c.1 * k.block post g b i.1 c.1 i.2 c.2

/-- Certificate for a given pattern with posts (loose columns only). -/
structure SetUp (post : k.C → Matrix X X ℂ) : Prop where
  valid : k.Valid
  allows : k.Allows post
  dabs' (L : Layout ℝ X) : (k.dabs L).AllAt (modem L).sites
  det (b) : (k.oar b).det = 1
  minor (b) : (k.oar b ⊗ₖ (1 : Matrix X X ℂ)) *
    (k.rows post 1 b).submatrix id (fun p : k.Row b × X => ⟨k.mark b p.1, p.2⟩) = 1
  independent {col : k.C → Matrix X X ℂ} (hc : ∀ c, IsUnit (col c)) :
    k.FullRank post col
  kit (g : k.C → GL X ℂ) : k.Kit post g
  change (g : k.C → GL X ℂ) (b) : k.Change post g b

/-! ### Gluing -/

def leftVar {α β : Type} : (Σ _ : α, X) → (Σ _ : α ⊕ β, X) :=
  fun z => ⟨Sum.inl z.1, z.2⟩

def rightVar {α β : Type} : (Σ _ : β, X) → (Σ _ : α ⊕ β, X) :=
  fun z => ⟨Sum.inr z.1, z.2⟩

variable (X)

/-- Static recipe works: valid shape with allowed post gives
the reduction certificates above; here also the solution sets
glue as indicated. -/
structure Rudder : Prop where
  setup {k : ScalarPivot} {post : k.C → Matrix X X ℂ}
    (h : k.Valid) (a : k.Allows post) : k.SetUp post
  single_sol (col : Unit → Matrix X X ℂ) (v z) :
    single.Sol 1 col v z ↔ col () *ᵥ (fun x => v ⟨(), x⟩) = z
  join_sol (x y : ScalarPivot) (M : Matrix X X ℂ) (post col col' v z) :
    (x.join y).Sol (Sum.elim (fun _ => M) post) (Sum.elim col col') v z ↔
      ∃ u w, x.Sol 1 col (v ∘ leftVar) u ∧
             y.Sol post col' (v ∘ rightVar) w ∧
             M *ᵥ u + w = z
  meet_sol (x y : ScalarPivot)
    (col : x.C → Matrix X X ℂ) (col' v z) :
    (x.meet y).Sol 1 (Sum.elim col col') v z ↔
      x.Sol 1 col (v ∘ leftVar) z ∧ y.Sol 1 col' (v ∘ rightVar) z

end OAI.NumberTheory.Transcendence.VolumeComparison.ScalarPivot
