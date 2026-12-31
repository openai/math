module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestPaint
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Scope

/-!
# Author checkpoint: surface contract of full tester
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open Supply PIT Emission Probe _root_.CategoryTheory

variable {I : Type} {M : Machine I} {K : Ac.{0}} [Tensor K] {T : Theme I}

namespace Stock
variable {σ : Type} [Finite σ] {d : σ → ℕ} (S : Stock M)

/-- Pencil the literal atlas formula `box`, `arrow` (all levels and powers). -/
structure Literal {s : Lab.Stencil σ S.F} (A : Atlas M d) (o : Entry I Idle)
    (θ : σ → ℚ →+ Entry I Idle) (p : S.test.Pencil d s) : Prop where
  ok (x) : S.OK (A.sheet o θ x)
  go {x y} (f : bundle d x ⟶ bundle d y) :
    S.book.Go false (A.sheet o θ x) (A.sheet o θ y) (A.arrow f)
  obj (x) : p.f.obj (bundle d x) = ⟨_,ok x⟩
  map {x y} (f : bundle d x ⟶ bundle d y) :
    p.f.map f ≫ eqToHom (obj y) =
      eqToHom (obj x) ≫ S.book.arrow _ _ (A.arrow f)

end Stock

variable [Serre.Available.{0}]

structure Surface (P : Bonus.Port K T) (s : ℕ → ℕ) (π : (I → Tokens) → Prop) : Prop
    extends Pair P s π where
  context a : (P.bill.context (P.key a)).OK (stock P π).s
  glint a p (h : (roll P π).live a p) :
    let x := P.bill.context (P.key a)
    (stock P π).spot x p ∧
      Glint (stock P π).s x.stamp.mark (x.sheet * p.val)
  detects : (stock P π).Detects
  axis (W) : (stock P π).Used W →
    ∃ (A : Atlas P.M (P.F.degrees s)), ∃ θ,
      (stock P π).Prism (P.F.window P.F) A 0 θ ∧
      apartFrom (stock P π).s W A.whole ∧ A.origin = .unit _ ∧
      ∃ p : Axis P (studio P π) s, (studio P π).High p ∧
        (stock P π).Literal A 0 θ p

class SurfaceLaw : Prop where
  holds {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) {π}
    (a : (stock P π).Arsenal s) :
    Surface P s π

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
