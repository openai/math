module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod
public import OAI.NumberTheory.Transcendence.Lefschetz.HSOps

/-! Singular cell cohomology of disjoint unions. -/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Cell

open Betti Opposite

variable {C : Type*} [Category* C] {ι : Type*}

theorem bijective_cohNat_family
    (X : Cell C) {Q : Cᵒᵖ ⥤ Cx} {P : ι → Cᵒᵖ ⥤ Cx}
    (f : ∀ i, Cx.NatX Q (P i))
    (hf : ∀ j n, Bijective (fun x i => ((f i).app (op (X.X j))).f n x))
    (n : ℤ) :
    Bijective (fun x i => (X.cohNat (f i)).H n x) := by
  apply Cx.pi.bijective_H
  intro q
  constructor
  · intro x y h
    ext j a
    apply (hf j a).injective
    exact funext fun i => congrArg (fun z => z.val j a) (congrFun h i)
  · intro y
    choose x hx using (fun j a => (hf j a).surjective (fun i => (y i).val j a))
    refine ⟨⟨x, ?_⟩, funext fun i => ?_⟩
    · intro j a h
      apply (hf j a).injective
      funext i
      exact (congrFun (hx j a) i).trans (((y i).supp j a h).trans (map_zero _).symm)
    · ext j a
      exact congrFun (hx j a) i

variable (R : Type) [CommRing R]

theorem bijective_natS_of_sigma (X : Cell C) {F : ι → C ⥤ TopCat.{0}} {G : C ⥤ TopCat.{0}}
    (f : ∀ i, F i ⟶ G)
    (hf : ∀ j, IsHomeomorph (fun x : Σ i, (F i).obj (X.X j) => (f x.1).app _ x.2))
    (n : ℤ) :
    Bijective (fun x i => X.natS R n (f i) x) :=
  X.bijective_cohNat_family (fun i => viaPull R (f i))
    (fun j => bijective_pull_of_sigma R
      (fun i => ((f i).app (X.X j)).hom) (hf j)) n

theorem bijective_pullS_single_of_sigma
    (F : C ⥤ TopCat.{0}) {A : ι → C} {B : C}
    (f : ∀ i, A i ⟶ B)
    (hf : IsHomeomorph (fun x : Σ i, F.obj (A i) => F.map (f x.1) x.2))
    (n : ℤ) :
    Bijective (fun x i => pullS F R n (singleMap (f i)) x) := by
  let e := Equiv.piCongrRight (fun i => (singleS F R n (A i)).toEquiv)
  rw [← Bijective.of_comp_iff' e.bijective]
  have h : e ∘ (fun x i => pullS F R n (singleMap (f i)) x) =
      (fun y i => pullH R (F.map (f i)).hom n y) ∘ singleS F R n B :=
    funext fun x => funext fun i => singleS_pullS F R (f i) x
  rw [h]
  exact (bijective_pull_H_of_sigma R _ hf n).comp (singleS F R n B).bijective

end OAI.NumberTheory.Transcendence.Cell
