module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Motif

/-! Mirrored pullbacks need not coincide. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

open _root_.CategoryTheory AG Wall

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
  (hp : ∀ x : k, ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x)
variable [ChowBM k] [Biv (Space k)] [Orientation k]

def Obverse (d : QC.Line (chain p k [y, x])) : Prop :=
  ∀ {A} {o : (chord p k hp).r.Spark A} (f : (chord p k hp).r.Bonfire o) {B l l'}
    (P : (chord p k hp).r.Roll A f.M B l l') {m : ℕ}
    (k₀ : (chord p k hp).shape.Fits m l) (k₁ : (chord p k hp).r.dst.Fits m l')
    (w : P.Wake f.f.stamp k₀ k₁)
    (z : AG.A (uAtlas p k σ [x, y] m)),
    AG.A.pull ((w.play (chord p k hp).z).map ≫ uGear.snd ..)
        (AG.A.pull (returnLeg.path ..) (c1 d)) ≠
      AG.A.pull ((w.play (chord p k hp).z).map ≫ uGear.fst ..) z

variable [JetOrientation p k 2 Unit] [ChainOrientation p k 2 Unit]
  [MarkerOrientation p k 2 Unit]

def Displays (d : QC.Line (chain p k [y, x])) : Prop :=
  ∀ {a t m : ℕ}, MarkRange [y, x] a t m →
    ∃ α : Op (bounded p k σ [y, x] a).toPt, α.HasDegree (-1) ∧
      (bounded.pd t m α).post (uBranch.pieceProject ..) (Category.comp_id _) =
        A.pull (returnLeg.path ..) (c1 d)

/-- A discrepancy on pulling back from the two chains of an actual
two-step exchange, even forgetting the support, exhibited by compact
marked input at any sufficiently high level of precision.
-/
def Mirror : Prop :=
  ∃ d, Displays p k d ∧ Obverse p k hp d

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
