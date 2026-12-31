module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Selection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.AG.TopAPI
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.ChowPoint

/-! # Calibrated cycles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} (Y : Deck O σ)

def timeSec : (QC.unit Y.space).Sec where
  eval y := core.proj R.p _ (Y.t.app y)
  naturality f y := by
    subst_vars
    rw [Y.t.naturality]
    exact (ConcreteCategory.congr_hom (core.map_proj R.p f) _).symm

def vRaw : Y.space ⟶ (R.line ×ₛ S.atlas O.level) ×ₛ R.meadow σ :=
  prod.lift (Y.map ≫ O.forget) Y.vec

def oneChart (R : Roster) : R.line ⟶ R.meadow Unit :=
  ⟨fun t _ => t, fun _ _ => rfl⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def deckOp (S : Shape R) (l : ℕ) [NeZero l] (σ : Type) :
    AbsOp ((R.line ×ₛ S.atlas l) ×ₛ R.meadow σ) :=
  boxOp (prod.isPullback ..)
    (boxOp (prod.isPullback ..) (R.chartOp _ (oneChart R)) (S.atlasOp l))
    (R.meadowOp _)


variable [Good (pt R.k)] [ChartChow R.k] {m n : ℤ}

/-- Total cycle criterion: raw orientation away from specialization. -/
def Flow [NeZero O.level] (θ : ECy Y.space m) : Prop :=
  ∀ {U : Space R.k} (u : U ⟶ Y.space), PQPChart u → Set.range (ptMap u) ⊆ Y.generic →
    ECy.eval u θ =
    ((deckOp S O.level σ).chain (flatOp (u ≫ Y.vRaw))).eval (ptClass _)

/-- Full special cycle by cutting. -/
def fall (θ : ECy Y.space m) (n : ℤ) : ECy Y.special.space n :=
  ECy.cap (eulerAt Y.timeSec Y.spIncl) n θ

/-- Selected cycle criterion. -/
def Landing (θ : ECy Y.space m) (s : Y.special.gd.Pixel) (z : ECy s.space n) : Prop :=
  ∀ x ∈ s.set, HasDim x n →
    ECy.coeff x (ECy.push s.inc z) = ECy.coeff x (Y.fall θ n)

/-- Calibrated selected cycle. -/
def Wet [NeZero O.level] (s : Y.special.gd.Pixel) (z : ECy s.space n) : Prop :=
  ∃ θ : ECy Y.space (n + 1), Y.Flow θ ∧ Y.Landing θ s z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
