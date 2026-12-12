module

public import OAI.NumberTheory.Transcendence.Geo.Affine.PairSystem
public import OAI.NumberTheory.Transcendence.Geo.Gauge.FinBasis
public import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
import OAI.NumberTheory.Transcendence.Geo.Gauge.Construction
import OAI.NumberTheory.Transcendence.Geo.Gauge.Zigzag
import OAI.NumberTheory.Transcendence.Geo.Betti.ExciseCup

/-! # Subquotient propagation in the quiver of pairs
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine.PairVertex

open Cell Groups

variable {K : Type} [Field K] (s : K →+* ℂ) [HBFinite]

/-- The system of a vertex, with a picked basis on pair cohomology. -/
abbrev canon (V : PairVertex K) :=
  (V.obj.gsys s V.n (V.obj.finBBasis s V.n)).tateTwist (GSys.tate s) V.t

lemma canon_empty (V : PairVertex K) [IsEmpty V.Y.X]
    {m : Type} [DecidableEq m] [Fintype m] (b : (single V.X).BBasis s V.n m) :
    (V.canon s).Subquotient (((single V.X).gsys s V.n b).tateTwist (GSys.tate s) V.t) := by
  have : IsEmpty (V.Y.pt (Sp.pt s)) := ⟨fun y => isEmptyElim y.val.support⟩
  apply RSys.Subquotient.tateTwist
  refine subquotient_gsys_mono s (inCone (singleMap V.i)) _ b ?_
  intro x y hxy
  apply (pairB (Sp.pt s) ℚ V.n V.i).injective
  apply (Betti.πH_isEmpty ℚ _ _).1
  rw [πH_pairB, πH_pairB, hxy]

private abbrev bq (V : PairVertex K) :=
  (V.obj.finBBasis s V.n).map (V.pairIso s ℚ)

private lemma eq_canon (V : PairVertex K) : V.system s (bq s V) = V.canon s := by
  have e : V.basisB s (bq s V) = V.obj.finBBasis s V.n := by
    ext i
    unfold basisB bq
    simp
  rw [system, e]

lemma canon_propagates [KunB] (P : RSys.Pred ⊤ (Gauge s))
    (hp : ∀ {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : GSys s m} {Y : GSys s n}, P Y → X.Subquotient Y → P X) :
    Propagates (stabilization s ℚ) (fun V => P (V.canon s)) := by
  intro V A B W f g h hf hg hh onto det pw
  apply hp pw
  rw [← eq_canon, ← eq_canon]
  exact RSys.Subquotient.of_zigzag_linear (k := ℚ)
    (bx := bq s V) (ba := bq s A) (bb := bq s B) (bw := bq s W)
    (isHom_arrow hf _ _) (isHom_arrow hg _ _) (isHom_arrow hh _ _) onto det
end OAI.NumberTheory.Transcendence.TopAffine.PairVertex
