module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Scales
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Paint

/-! # Reading a polynomial as a weak K sample -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG Space _root_.CategoryTheory

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]

variable {k} in
def Sample {X Y : Node k} (u : Y.Map X)
    {ι : Type} [Finite ι] (H : (ι → ℝ) →ₗ[ℝ] EPicR Y.gd)
    (n : ℕ) (α : X.E) (A : MvPolynomial ι ℂ) : Prop :=
  (∃ x : X.K, EO.part n (EO.charge x) = EO.part n α) →
    ∃ y : X.K, EO.part n (EO.charge y) = EO.part n α ∧ Y.Match H n (u.kPull y) A

class SampleAPI [Orientation k] : Prop where
  paint {X Y : Node k} (u : Y.Map X)
    {ι : Type} [Finite ι] {H : (ι → ℝ) →ₗ[ℝ] EPicR Y.gd} {n α}
    {U τ} {L : τ → _} {P}
    (e : X.Paint U n α L P) (inside : ∀ y, ptMap u.f y ∈ U)
    {x : τ → _} (meas : ∀ l, EPicR.cls ((L l).pull u.map) = H (x l)) :
    Sample u H n α (MvPolynomial.aeval (fun l => Dir (x l)) P)
  imprint {X Y : Node k} (u : Y.Map X)
    {ι : Type} [Finite ι] {H : (ι → ℝ) →ₗ[ℝ] EPicR Y.gd} {n α}
    {U d τ} {L : τ → _} {P}
    (e : X.Print U n α d L P) (inside : ∀ y, ptMap u.f y ∈ U)
    {x : τ → _} (meas : ∀ l, EPicR.cls ((L l).pull u.map) = H (x l))
    {v} (factor : -EPicR.cls (d.L.pull u.map) = H v) :
    Sample u H n α ((MvPolynomial.aeval (fun l => Dir (x l)) P) * Dir v)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
