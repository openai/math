module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Basic

/-!
# Images and coefficients

Support of a simplicial chain; criterion for belonging to the image of a map.
-/

public section
noncomputable section

open CategoryTheory Simplicial Opposite

universe u

namespace OAI.NumberTheory.Transcendence.SC
open Cx

variable {X Y : SSet.{u}} {A : Type*} [AddCommGroup A]
  {n : ℕ} {i : ℤ}

@[expose] def coefficients (h : -(n:ℤ)=i) : (chain A X).E i ≃+ (X _⦋n⦌ →₀ A) :=
  (place (free A X) h).symm

lemma coefficients_single (h : -(n:ℤ)=i) (x : X _⦋n⦌) (a : A) :
    coefficients h (single X h x a) = Finsupp.single x a :=
  (place (free A X) h).symm_apply_apply _

lemma coefficients_map (f : X ⟶ Y) (h : -(n:ℤ)=i) (z : (chain A X).E i) :
    coefficients h ((chainMap A f).f i z) =
      Finsupp.mapDomain (f.app _) (coefficients h z) := by
  obtain ⟨x,rfl⟩ := (place (free A X) h).surjective z
  erw [chainMap, simpMap_place, coefficients, coefficients,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  rfl


lemma sum_coefficients (h : -(n:ℤ)=i) (z : (chain A X).E i) :
    ∑ x ∈ (coefficients h z).support, single X h x (coefficients h z x) = z := by
  apply (coefficients h).injective
  simp only [map_sum, coefficients_single]
  exact Finsupp.sum_single _

lemma range_chainMap (f : X ⟶ Y) (h : -(n:ℤ)=i) (z : (chain A Y).E i) :
    z ∈ Set.range ((chainMap A f).f i) ↔
      ∀ x ∈ (coefficients h z).support, x ∈ Set.range (f.app _) := by
  constructor
  · rintro ⟨w,rfl⟩ x hx
    rw [coefficients_map, Finsupp.mem_support_iff] at hx
    exact Finsupp.mem_range_of_mapDomain_ne_zero hx
  · intro hw
    rw [← sum_coefficients h z]
    change _ ∈ ((chainMap A f).f i).range
    refine sum_mem fun x hx => ?_
    obtain ⟨y,rfl⟩ := hw x hx
    exact ⟨_, chainMap_single ..⟩

variable (A)

lemma injective_chainMap (f : X ⟶ Y)
    (hf : ∀ n, Function.Injective (f.app (op ⦋n⦌))) (i : ℤ) :
    Function.Injective ((chainMap A f).f i) := by
  intro x y e
  rcases neg_nat_or_pos i with ⟨n,h⟩|hi
  · apply (coefficients h).injective
    apply Finsupp.mapDomain_injective (hf n)
    rw [← coefficients_map, ← coefficients_map, e]
  · exact (chain_isLE _ _ _ hi).allEq ..


lemma surjective_chainMap (f : X ⟶ Y)
    (hf : ∀ n, Function.Surjective (f.app (op ⦋n⦌))) (i : ℤ) :
    Function.Surjective ((chainMap A f).f i) := by
  intro z
  rcases neg_nat_or_pos i with ⟨n,h⟩|hi
  · exact (range_chainMap f h z).mpr (fun x _ => hf n x)
  · exact ⟨0, (chain_isLE _ _ _ hi).allEq ..⟩

lemma bijective_chainMap (f : X ⟶ Y)
    (hf : ∀ n, Function.Bijective (f.app (op ⦋n⦌))) (i : ℤ) :
    Function.Bijective ((chainMap A f).f i) :=
  ⟨injective_chainMap _ _ (fun n => (hf n).1) i, surjective_chainMap _ _ (fun n => (hf n).2) i⟩

lemma qiso_chainMap (f : X ⟶ Y)
    (hf : ∀ n, Function.Bijective (f.app (op ⦋n⦌))) :
    (chainMap A f).Qiso :=
  Hom.qiso_of_bijective _ (bijective_chainMap A f hf)

lemma injective_comp {C : Type*} [Category* C] {D : Type*} [Category* D]
    (F : C ⥤ D) [F.Faithful] (h : Function.Injective F.obj)
    (J : Type*) [Category* J] :
    Function.Injective fun G : J ⥤ C => G ⋙ F := by
  intro G H e
  refine CategoryTheory.Functor.ext (fun j => h (congrArg (fun P => P.obj j) e)) ?_
  intro i j f
  apply F.map_injective
  simp [eqToHom_map]
  exact Functor.congr_hom e f

universe v
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  (F : C ⥤ D) [F.Faithful] (h : Function.Injective F.obj)
include h

lemma injective_nerveMap (a) : Function.Injective ((nerveMap F).app a) :=
  injective_comp F h _

lemma injective_barMap (i : ℤ) : Function.Injective ((barMap F).f i) :=
  injective_chainMap _ _ (fun _ => injective_nerveMap F h _) i

end OAI.NumberTheory.Transcendence.SC
