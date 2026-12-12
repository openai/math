module

public import OAI.NumberTheory.Transcendence.Geo.Affine.PairInduction

/-! # The one-boundary suspension (transfer spec)

A suspension is an extension of X × Gm over X, with added points only
above D where it restricts along a family D × A¹. This spec is about
the cohomological effect; existence with SNC properties is separate.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open PairVertex SFT Set

variable {K : Type} [Field K] {D X : SchFT K}

/-- A suspension at D in X (we will use closed immersions). -/
structure Suspension (d : D ⟶ X) where
  space : SchFT K
  q : space ⟶ X
  k : X.prod (Gm K) ⟶ space
  v : D.prod (A1 K) ⟶ space
  k_q : k ≫ q = fst _ _
  v_q : v ≫ q = fst _ _ ≫ d
  vertical : prodMap (𝟙 D) (Gm.toA1 K) ≫ v = prodMap d (𝟙 (Gm K)) ≫ k
  [openImmersion : IsOpenImmersion k.hom]
  cover : ∀ x, q.hom x ∈ range d.hom ∨ x ∈ range k.hom

attribute [instance] Suspension.openImmersion
attribute [reassoc (attr := simp)] Suspension.k_q Suspension.v_q

/-- Given D and B closed in X, transfer from the suspended pair relative
to B to the original pair relative to D ∪ B. -/
def SuspensionTransfer : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {s : K →+* ℂ} {F : Type} [Field F]
    {st : Stabilization s F} {P : PairVertex K → Prop}
    (_ : Propagates st P)
    {D X Y : SchFT K} (d : D ⟶ X) [IsClosedImmersion d.hom] (S : Suspension d)
    (B : Set X.X) (i : Y ⟶ X) [IsClosedImmersion i.hom] (n t : ℤ),
    IsClosed B → range i.hom = range d.hom ∪ B →
    (∀ {R : SchFT K} (b : R ⟶ S.space) [IsClosedImmersion b.hom],
      range b.hom = S.q.hom ⁻¹' B → P (of b (n+1) (t+1))) →
    P (of i n t)

end OAI.NumberTheory.Transcendence.TopAffine
