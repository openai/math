module

public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Wing

/-!
# Projection on substand
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Crystal

variable {L R : Finset ℕ}

abbrev Depth (S : FieldSetup F) (Z : Finset ℕ) := S.Pegboard Z → ℝ

def proj (h : L ⊆ Z) (x : Depth S Z) : Depth S L :=
  fun i => x (⟨i.1, h i.1.2⟩, i.2)

lemma proj_cone {v : I → Venue l y} {N : Stand v Z} (h : L ⊆ Z)
    {x : Depth S Z} (hx : x ∈ N.cone) :
    proj h x ∈ (N.restrict h).cone :=
  fun _ => hx _

lemma proj_wing {v : I → Venue l y} {N : Stand v Z} (h : L ⊆ Z)
    {x : Depth S Z} (hx : x ∈ wing N.cone) :
    proj h x ∈ wing (N.restrict h).cone := by
  refine ⟨?_, fun _ => hx.2 _⟩
  have hc : Continuous (proj (S := S) h) := continuous_pi fun _ => continuous_apply _
  exact Set.MapsTo.closure (f := proj h) (fun _ => proj_cone h) hc hx.1

lemma proj_prod {M : Type*} [CommMonoid M] (f : Z → M)
    (l : L ⊆ Z) (r : R ⊆ Z) (eq : L ∪ R = Z) (dis : Disjoint L R) :
    ∏ i, f i = (∏ i : L, f ⟨i, l i.2⟩) * ∏ i : R, f ⟨i, r i.2⟩ := by
  let g i := if hi : i ∈ Z then f ⟨i, hi⟩ else 1
  have e (A : Finset ℕ) (h : A ⊆ Z) : ∏ i : A, f ⟨i, h i.2⟩ = ∏ i ∈ A, g i := by
    refine (Finset.prod_congr rfl ?_).trans (Finset.prod_attach A g)
    intro i _
    simp [g, h i.2]
  rw [e L l, e R r, ← Finset.prod_union dis]
  exact (e Z (by rfl)).trans (Finset.prod_congr eq.symm (fun _ _ => rfl))

abbrev dim (S : FieldSetup F) (Z : Finset ℕ) := Fintype.card (S.Pegboard Z)

lemma dim_add (eq : L ∪ R = Z) (dis : Disjoint L R) :
    dim S Z = dim S L + dim S R := by
  simp [dim, FieldSetup.Pegboard, ← eq, Finset.card_union_of_disjoint dis, add_mul]

lemma proj_depth_product (l : L ⊆ Z) (r : R ⊆ Z) (eq : L ∪ R = Z) (dis : Disjoint L R)
    (x : Depth S Z) :
    (∏ i, x i) = (∏ i, proj l x i) * ∏ i, proj r x i := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type (proj l x),
      Fintype.prod_prod_type (proj r x)]
  exact proj_prod _ l r eq dis

lemma area_product {v : I → Venue l y} (N : Stand v Z)
    (l : L ⊆ Z) (r : R ⊆ Z) (eq : L ∪ R = Z) (dis : Disjoint L R) :
    N.area = (N.restrict l).area * (N.restrict r).area :=
  proj_prod _ l r eq dis

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
