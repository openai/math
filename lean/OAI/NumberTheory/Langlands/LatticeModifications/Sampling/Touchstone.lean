module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Alto
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CladGoal

/-! # Data for an arc center -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}

variable (ct) in
/-- Integral data to be matched at the center of the arc. -/
structure Touch (c : Alto B i) (δ : ℝ) where
  cmd : D.Stone
  f : C.Tune F.osc
  w : F.Vec σ
  lift : c.a.A ⟶ F.ring
  render : c.a.point lift = ct.pt cmd f.toFramed w
  loc : c.K.Reg c.L ⟶ F.ring
  agrees : f.mer.Agrees (objective c.b.main.badge loc).mer δ

/-- Touching at a test, with slack. -/
def Touch.Seed (W : World C σ X) (ℓ : D.Stone) (u : X → ℝ) (t : Fin d → ℝ)
    {c : Alto B i} {δ} (x : Touch ct c δ) (k : ℝ) : Prop :=
  x.cmd ∈ c.b.event r ∧
    (∃ j : R.JAll, op j • ℓ = x.cmd ∧ ∃ y, W.has x.f.toFramed x.w y ∧ u (j • y) < k) ∧
    ∀ j, j < i → c.a.sight x.lift j ≤ Real.exp (-t j) * c.a.sight x.lift i


variable {c : Alto B i} {δ : ℝ}

/-- Top of a vanishing-length curve. -/
structure Touch.Crown (L : Filter (Touch ct c δ)) : Prop where
  pos : 0 < δ
  ne : L.NeBot
  full (z) : z ≠ 0 → Tendsto (fun x => ‖(x.loc z : unitBall F.K)‖) L (𝓝 1)
  near (a) : ∃ r < (1 : ℝ),
    ∀ᶠ x in L, ‖(x.lift a - x.loc (c.g a) : unitBall F.K)‖ ≤ r

variable (ct W) in
def Gleaming (ℓ : D.Stone) (u : X → ℝ) (t : Fin d → ℝ) (c : Alto B i) (k : ℝ) : Prop :=
  ∃ (δ : ℝ) (L : Filter (Touch ct c δ)), Touch.Crown L ∧
    ∀ b, k < b → ∀ᶠ x in L, x.Seed W ℓ u t b

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
