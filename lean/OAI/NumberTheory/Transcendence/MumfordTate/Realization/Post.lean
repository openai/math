module

public import OAI.NumberTheory.Transcendence.Geo.Point.Rational
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import OAI.NumberTheory.Transcendence.Geo.Betti.Post
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! Restriction to ℚ by forgetting the field of geometry. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.Cell

/-- For any cell over an algebraic extension, there is a cell over ℚ and an
arrow giving simultaneous surjections onto cohomology. -/
class ForgetToQ : Prop where
  exists_surj {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (X : Cell (SchFT k)) :
    ∃ (Y : Cell (SchFT ℚ)) (f : Along X Y (Sp.map (algebraMap ℚ k))),
      ∀ (R : Type) [CommRing R] (i : ℤ) (s : (Sp k).pt ℂ) (t : (Sp ℚ).pt ℂ),
        Surjective (f.pullB R i (s := s) (Subsingleton.elim _ t))
lemma bijective_pullB_toPost {S T : Scheme.{0}}
    (u : S ⟶ T) [IsSFT u] (t : T.pt ℂ) [DiscreteTopology (u.fiberPt t)]
    (X : Cell (SFT S)) (R : Type) [CommRing R] (i : ℤ) :
    Bijective (fun x (s : u.fiberPt t) => (X.toPost u).pullB R i s.2 x) := by
  simp only [Along.pullB_toPost]
  exact (X.bijective_anToPost u t R i).comp (X.mapS _ _ _ _).bijective


lemma surjective_pullB_toPost {S T : Scheme.{0}}
    (u : S ⟶ T) [IsSFT u] {s : S.pt ℂ} {t : T.pt ℂ} [DiscreteTopology (u.fiberPt t)]
    (X : Cell (SFT S)) (R : Type) [CommRing R] (i : ℤ) (h : u.pt s = t) :
    Surjective ((X.toPost u).pullB R i h) :=
  (surjective_eval (⟨s,h⟩ : u.fiberPt t)).comp (X.bijective_pullB_toPost u t R i).2
variable (k : Type) [Field k] [NumberField k]

lemma sftQ : IsSFT (Sp.map (algebraMap ℚ k)) :=
  (SFT.aff ℚ k).sft

attribute [local instance] sftQ

variable {k}

abbrev postQ (X : Cell (SchFT k)) : Cell (SchFT ℚ) :=
  X.post (Sp.map (algebraMap ℚ k))

abbrev toPostQ (X : Cell (SchFT k)) : Along X X.postQ (Sp.map (algebraMap ℚ k)) :=
  X.toPost _

lemma discrete_sp_nf : DiscreteTopology ((Sp k).pt ℂ) := by
  have : Finite ((Sp k).pt ℂ) := Finite.of_equiv _ Sp.ptEquiv.symm
  infer_instance

lemma bijective_pullB_toPostQ (X : Cell (SchFT k)) (t : (Sp ℚ).pt ℂ)
    (R : Type) [CommRing R] (i : ℤ) :
    Bijective (fun x (s : k →+* ℂ) =>
      (X.toPostQ.pullB R i (Subsingleton.elim _ t) x : X.HB (Sp.pt s) R i)) := by
  let u := Sp.map (algebraMap ℚ k)
  let e : (k →+* ℂ) ≃ u.fiberPt t :=
    Sp.ptEquiv.symm.trans (Equiv.subtypeUnivEquiv (fun _ ↦ Subsingleton.elim ..)).symm
  let p := Equiv.piCongrLeft (fun s => X.HB s.1 R i) e
  have : DiscreteTopology ((Sp k).pt ℂ) := discrete_sp_nf
  exact p.symm.bijective.comp (X.bijective_pullB_toPost u t R i)

variable (X : Cell (SchFT k)) (t : (Sp ℚ).pt ℂ) (R : Type) [CommRing R] (i : ℤ)

lemma surjective_pullB_toPostQ (s : (Sp k).pt ℂ) :
    Surjective (X.toPostQ.pullB R i (s := s) (Subsingleton.elim _ t)) := by
  have : DiscreteTopology ((Sp k).pt ℂ) := discrete_sp_nf
  exact X.surjective_pullB_toPost _ _ _ _

def postQB : X.postQ.HB t R i ≃ₗ[R] (s : k →+* ℂ) → X.HB (Sp.pt s) R i :=
  .ofBijective (.pi fun _ => X.toPostQ.pullB _ _ (Subsingleton.elim ..))
    (X.bijective_pullB_toPostQ t R i)

lemma postQB_apply (x) (s) :
    X.postQB t R i x s = X.toPostQ.pullB _ _ (Subsingleton.elim ..) x := rfl

/-! ## Artin example -/

open CategoryTheory

variable (k)

/-- Artin: Spec(k) over ℚ. -/
abbrev artin : Cell (SchFT ℚ) :=
  single ((SFT.base (Sp k)).post (Sp.map (algebraMap ℚ k)))

/-- Canonical point of the Artin scheme over k. -/
abbrev artinPt :
    Along (single (SFT.base (Sp k))) (artin k) (Sp.map (algebraMap ℚ k)) :=
  Along.single _ (𝟙 (Sp k)) (Subsingleton.elim ..)

/-- Coordinate ring of functions on Betti points. -/
def artinB : (artin k).HB t R 0 ≃ₗ[R] ((k →+* ℂ) → R) :=
  let X := SFT.base (Sp k)
  (pullBIso t R 0 (mapSingleIso (SFT.postFunctor (Sp.map (algebraMap ℚ k))) X)).trans <|
    ((single X).postQB t R 0).trans <|
      LinearEquiv.piCongrRight fun s => (unitB (Sp.pt s) R).symm

lemma pullB_artinPt (x) (s : k →+* ℂ) :
    (artinPt k).pullB R 0 (Subsingleton.elim _ t) x =
      unitB (Sp.pt s) R (artinB k t R x s) := by
  let X := SFT.base (Sp k)
  let u := Sp.map (algebraMap ℚ k)
  have : artinPt k = ((single X).toPost u).rcomp (mapSingleIso (SFT.postFunctor u) X).hom :=
    Along.single_toPost u X
  erw [this, Along.pullB_rcomp]
  apply (unitB (Sp.pt s) R).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  rfl

def artinBBasis : Module.Basis (k →+* ℂ) R ((artin k).HB t R 0) :=
  (Pi.basisFun R (k →+* ℂ)).map (artinB k t R).symm

lemma artinB_artinBBasis [DecidableEq (k →+* ℂ)] (j) (s : k →+* ℂ) :
    artinB k t R ((artinBBasis k t R) j) s = if s = j then 1 else 0 := by
  simp [artinBBasis, Pi.single_apply]

end OAI.NumberTheory.Transcendence.Cell
