module

public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB

/-! # Upper bounds on cohomological amplitude
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

open Betti
open scoped TensorProduct

variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Field R]

def Upper (X : SFT S) (d : ℤ) : Prop :=
  ∀ i > d, Subsingleton ((single X).HB s R i)

variable {s R} {X Y : SFT S} {d d' : ℤ}

lemma upper_iff : Upper s R X d ↔ ∀ i > d, Subsingleton (cohom R (X.pt s) i) :=
  ⟨fun h i hi => letI := h i hi; (singleB s R i X).surjective.subsingleton,
    fun h i hi => letI := h i hi; (singleB s R i X).injective.subsingleton⟩

lemma Upper.iso (h : Upper s R X d) (e : X ≅ Y) : Upper s R Y d :=
  fun i hi =>
    let : Subsingleton (((singleFunctor (SFT S)).obj X).HB s R i) := h i hi
    (pullBIso s R i ((singleFunctor _).mapIso e)).injective.subsingleton

lemma Upper.prod [KunB] (hx : Upper s R X d) (hy : Upper s R Y d') :
    Upper s R (X.prod Y) (d+d') := by
  intro i hi
  suffices Subsingleton ((tensor (SFT.prodFunctor S) (single X) (single Y)).HB s R i) from
    (pullBIso s R i (tensorSingleIso (SFT.prodFunctor _) X Y)).injective.subsingleton
  refine kunB_subsingleton s R (single X) (single Y) (fun a b e => ?_)
  rcases show a > d ∨ b > d' by omega with ha | hb
  · let := hx a ha; infer_instance
  · let := hy b hb; infer_instance
end OAI.NumberTheory.Transcendence.Cell
