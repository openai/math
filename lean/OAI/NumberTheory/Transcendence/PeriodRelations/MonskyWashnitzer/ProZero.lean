module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Excision
public import OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological

/-!
# Pro-zero lemma on a total space

We consider an inverse system `X` of closed subschemes of the total
space `B` of a sum of twists on projective space. Assume the transition
maps (up to some cutoff) scale fiber coordinates by some small scalar.
The cohomology of the fiber of comparison, dagger to completed
de Rham, then transitions to zero over a bounded number of steps.

Statement only. Towards the projective crystalline comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open CategoryTheory AlgebraicGeometry Limits

variable {O : Type} [CommRing O]
  {P : Scheme} {n : Type} {L : n → P.Line}

structure ScaledChain (s : P ⟶ Sp O) (B : Tot L) where
  X : ℕ → SchFT O
  emb (i : ℕ) : (X i).X ⟶ B.space
  over (i : ℕ) : emb i ≫ B.π ≫ s = (X i).π
  [closed (i : ℕ) : IsClosedImmersion (emb i)]
  f {i j : ℕ} (h : i ≤ j) : X j ⟶ X i
  id (i : ℕ) : f (le_refl i) = 𝟙 _
  trans {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    f (h.trans h') = f h' ≫ f h

  c : ℕ → O
  compat (i : ℕ) : emb (i+1) ≫
      B.scale (s.spCoord (c i)) (fun x => (s.regAt_spCoord _ x).line) =
    (f (Nat.le_succ i)).hom ≫ emb i

attribute [instance] ScaledChain.closed

/-- Pro-zero lemma; bound depending only on base projective space index set and degree.
To use on a finite chain, one can stop scaling after the cutoff. -/
def TotProzero : Prop :=
  ∀ (ι : Type) [Finite ι] (m : ℤ), ∃ N : ℕ,
    ∀ {O K : Type} [CommRing O] [CommRing K] (F : Frame O K),
      RankOne O F.p → ¬ F.full → F.coeff.subtype.Finite →
      ∀ {n : Type} [Finite n] {d : n → ℕ}
        {B : Tot (fun i => PSpace.relO1 (Sp O) ι ^ d i)}
        (C : ScaledChain prod.fst B) (k : ℕ),
        N ≤ k → (∀ i < k, ¬ IsUnit (C.c i)) →
        (F.toCompleted.Dchange.fiberX.map (C.f (Nat.zero_le k)).op).H m = 0

lemma Base.frame_coeff_finite (B : Base) (h : B.ι.Finite) :
    B.frame.coeff.subtype.Finite :=
  RingHom.Finite.of_comp_finite (f := B.ι.rangeRestrict) h

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
