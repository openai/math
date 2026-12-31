module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Toll

/-! # Splicing prices to a homogeneous comparison scene

Syntax per Brocade Snap ABI. Here only the splice predicate. It lets
the Gold argument work when high tags may not literally coincide, as
long as on every active scene prices admit a homogeneous-scene
representation preserving nearness up to the cutoff. No claim of
such a splice's existence here. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} {S : Shape R}

def Brocade.Splice (m : Brocade S) (A : Ordnance S)
    (c : m.Seal A.D) (n : ℕ+) (base : S.Center) : Prop :=
  ∀ {F : FieldOver R.toGround} {C : Scene S F} {t}, A.Active C t →
    ∃ (C' : Scene S F) (σ : Tag R.p F.K) (h : ∀ i, C'.tag i = σ) (φ : C.Strings → C'.Strings),
      (∀ ⦃d : ℝ⦄ ⦃x y⦄, d ≤ (n:ℕ)*A.depth →
        C.Near (.const d) x y → C'.Near (.const d) (φ x) (φ y)) ∧
      (∀ ⦃U⦄ ⦃X : A.Rig⦄ ⦃e⦄, m.Prices c n U X e → ∀ x l,
        X.M.read X.r t x l e = base.toll C' σ h U ((n:ℕ)*A.depth) (φ x) l)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
