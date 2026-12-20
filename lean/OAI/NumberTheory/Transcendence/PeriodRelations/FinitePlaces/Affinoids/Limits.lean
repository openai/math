module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.Free
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Limits of affinoids

Affinoids have finite limits. We fix Cartesian monoidal structures,
with unit K. Also, both categories are essentially small.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids

open TateAlgebra CategoryTheory

variable {s : Flavor} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
open Limits

namespace Space

variable {W X Y Z : Space s K}

lemma bijective_of_iso (f : X ⟶ Y) [IsIso f] : Function.Bijective f.algh := by
  have l := congrArg Hom.algh (IsIso.inv_hom_id f)
  have r := congrArg Hom.algh (IsIso.hom_inv_id f)
  exact Function.bijective_iff_has_inverse.mpr
    ⟨(inv f).algh, DFunLike.congr_fun l, DFunLike.congr_fun r⟩

def iso (e : Y.A ≃ₐ[K] X.A) : X ≅ Y where
  hom := ⟨e.toAlgHom⟩
  inv := ⟨e.symm.toAlgHom⟩
  hom_inv_id := hom_ext (AlgHom.ext e.apply_symm_apply)
  inv_hom_id := hom_ext (AlgHom.ext e.symm_apply_apply)

lemma iso_of_bijective {f : X ⟶ Y} (h : Function.Bijective f.algh) : IsIso f :=
  (iso (.ofBijective _ h)).isIso_hom

/-- Closed immersion. -/
def Closed (i : Y ⟶ X) : Prop := Function.Surjective i.algh

namespace Closed

variable {i : Y ⟶ X}

lemma comp {j : X ⟶ W} (h : Closed i) (h' : Closed j) : Closed (i ≫ j) :=
  show Function.Surjective (i.algh ∘ j.algh) from Function.Surjective.comp h h'

lemma mono (h : Closed i) : Mono i := by
  constructor
  intro T f g e
  refine hom_ext (AlgHom.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := h y
  exact DFunLike.congr_fun (congrArg Hom.algh e) x

lemma lift (h : Closed i) (f : Z ⟶ X) (hf : RingHom.ker i.algh ≤ RingHom.ker f.algh) :
    ∃ g, g ≫ i = f :=
  ⟨_, hom_ext (i.algh.liftOfSurjective_comp h f.algh hf)⟩

end Closed

/-- Closed subspace. -/
def closed (X : Space s K) (I : Ideal X.A) : Space s K := .of _ (X.aff.quotient I)

def immersion (X : Space s K) (I : Ideal X.A) : closed X I ⟶ X :=
  ⟨Ideal.Quotient.mkₐ K I⟩

lemma closed_immersion (I) : Closed (immersion X I) :=
  Ideal.Quotient.mkₐ_surjective K I

instance (I) : Mono (immersion X I) := (closed_immersion I).mono

lemma immersion_ker (I) : RingHom.ker (immersion X I).algh = I :=
  Ideal.mk_ker

lemma lifts_immersion (I) (f : Y ⟶ X) (h : I ≤ RingHom.ker f.algh) :
    ∃ g, g ≫ immersion X I = f :=
  (closed_immersion I).lift f ((immersion_ker I).le.trans h)

lemma comp_ker_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    RingHom.ker g.algh ≤ RingHom.ker (f ≫ g).algh := by
  intro r hr
  rw [comp_algh, RingHom.mem_ker, AlgHom.comp_apply, RingHom.mem_ker.mp hr, map_zero]

lemma immersion_kills (I : Ideal X.A) {r : X.A} (h : r ∈ I) :
    (immersion X I).algh r = 0 := (immersion_ker I).ge h

/-- Presentation by a closed immersion into a ball. -/
lemma present (X : Space s K) : ∃ (ι : Type) (_ : Finite ι)
    (i : X ⟶ ball s K ι), Closed i := by
  obtain ⟨_, _, p, h⟩ := X.aff
  exact ⟨_, inferInstance, ⟨p⟩, h⟩

private lemma eq_limit (f g : X ⟶ Y) : HasLimit (parallelPair f g) := by
  let I := Ideal.span (Set.range fun r => f.algh r - g.algh r)
  have key {T} (a : T ⟶ X) :
      I ≤ RingHom.ker a.algh ↔ a ≫ f = a ≫ g := by
    unfold I
    rw [Ideal.span_le]
    refine ⟨fun h => hom_ext (AlgHom.ext fun r => ?_), ?_⟩
    · have e := RingHom.mem_ker.mp (h ⟨r, rfl⟩)
      rw [map_sub, sub_eq_zero] at e
      exact e
    · rintro e _ ⟨r, rfl⟩
      apply RingHom.mem_ker.mpr
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun (congrArg Hom.algh e) r
  have cond := (key _).mp (immersion_ker I).ge
  choose l hl using fun a : Fork f g => lifts_immersion I a.ι ((key _).mpr a.condition)
  exact ⟨⟨_, Fork.IsLimit.mk (Fork.ofι _ cond) l hl (fun a m e =>
    (cancel_mono (immersion X I)).mp (e.trans (hl a).symm))⟩⟩

variable [CompleteSpace K]

variable (s K) in
/-- Affinoid point. -/
@[implicit_reducible] def pt : Space s K := ⟨K, Free.of_field_finite⟩

variable (s K) in
def pt_terminal : IsTerminal (pt s K) :=
  .ofUniqueHom (fun Y => ⟨Algebra.ofId K Y.A⟩)
    (fun Y _ => hom_ext (@Subsingleton.elim (K →ₐ[K] Y.A) _ _ _))

variable [IsAlgClosed K]
  {ι κ : Type} [Finite ι] [Finite κ]

variable (s K) in
def restrict (e : ι → κ) : ball s K κ ⟶ ball s K ι :=
  toBall (coord s K ∘ e)

@[simp] lemma coords_restrict (e : ι → κ) (i : ι) :
    (restrict s K e).coords i = coord s K (e i) :=
  coords_toBall ..

lemma coords_comp_restrict (e : ι → κ) (f : X ⟶ ball s K κ) (i) :
    (f ≫ restrict s K e).coords i = f.coords (e i) := by
  rw [coords_comp, coords_restrict]
  rfl

lemma product (X Y : Space s K) : HasLimit (pair X Y) := by
  obtain ⟨ι, _, i, hi⟩ := X.present
  obtain ⟨κ, _, j, hj⟩ := Y.present
  have := hi.mono
  have := hj.mono
  let B := ball s K (ι ⊕ κ)
  let r : B ⟶ _ := restrict s K Sum.inl
  let t : B ⟶ _ := restrict s K Sum.inr
  let I := (RingHom.ker i.algh).map r.algh ⊔ (RingHom.ker j.algh).map t.algh
  have criterion {T} (h : T ⟶ B) :
      I ≤ RingHom.ker h.algh ↔
        RingHom.ker i.algh ≤ RingHom.ker (h ≫ r).algh ∧
        RingHom.ker j.algh ≤ RingHom.ker (h ≫ t).algh := by
    rw [sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    rfl
  let m := immersion B I
  obtain ⟨hr, ht⟩ := (criterion m).mp (immersion_ker I).ge
  obtain ⟨p, hp⟩ := hi.lift _ hr
  obtain ⟨q, hq⟩ := hj.lift _ ht
  have lift {T} (a : T ⟶ X) (b : T ⟶ Y) :
      ∃! l, l ≫ p = a ∧ l ≫ q = b := by
    let v := Sum.elim (a ≫ i).coords (b ≫ j).coords
    let f : T ⟶ B := toBall v
    have fr : f ≫ r = a ≫ i := ball_ext (fun k => by rw [coords_comp_restrict, coords_toBall]; rfl)
    have ft : f ≫ t = b ≫ j := ball_ext (fun k => by rw [coords_comp_restrict, coords_toBall]; rfl)
    obtain ⟨l, hl⟩ := lifts_immersion I f (by
      rw [criterion, fr, ft]; exact ⟨comp_ker_le .., comp_ker_le ..⟩)
    refine ⟨l, ⟨?_, ?_⟩, fun l' e => ?_⟩
    · rw [← cancel_mono i, Category.assoc, hp, ← Category.assoc, hl, fr]
    · rw [← cancel_mono j, Category.assoc, hq, ← Category.assoc, hl, ft]
    rw [← cancel_mono m, hl]
    apply ball_ext
    rintro (k|k)
    · rw [← coords_comp_restrict Sum.inl _ k, Category.assoc, ← hp, ← Category.assoc,
        e.1, ← fr, coords_comp_restrict]
    · rw [← coords_comp_restrict Sum.inr _ k, Category.assoc, ← hq, ← Category.assoc,
        e.2, ← ft, coords_comp_restrict]
  exact ⟨⟨BinaryFan.mk p q, BinaryFan.IsLimit.mk _ (fun a b => (lift a b).exists.choose)
    (fun a b => (lift a b).exists.choose_spec.1)
    (fun a b => (lift a b).exists.choose_spec.2)
    (fun a b _ h k => (lift a b).unique ⟨h, k⟩ (lift a b).exists.choose_spec)⟩⟩

instance : CartesianMonoidalCategory (Space s K) :=
  let c : CartesianMonoidalCategory (Space s K) :=
    .ofChosenFiniteProducts ⟨_, pt_terminal s K⟩ fun X Y => by
      have := product X Y
      exact getLimitCone (pair X Y)
  { c with tensorUnit := pt s K }

instance : BraidedCategory (Space s K) := .ofCartesianMonoidalCategory

instance : HasFiniteLimits (Space s K) := by
  have : HasEqualizers (Space s K) := by
    let : ∀ {X Y : Space s K} {f g : X ⟶ Y}, HasLimit (parallelPair f g) :=
      fun {_ _ _ _} => eq_limit _ _
    exact hasEqualizers_of_hasLimit_parallelPair _
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

open MonoidalCategory CartesianMonoidalCategory

lemma unit_pt : 𝟙_ (Space s K) = pt s K := rfl

lemma present_fin (X : Space s K) :
    ∃ n : ℕ, ∃ i : X ⟶ ball s K (Fin n), Closed i := by
  obtain ⟨σ, _, i, h⟩ := X.present
  let := Fintype.ofFinite σ
  let e := Fintype.equivFin σ
  refine ⟨_, i ≫ restrict s K e.symm, h.comp ?_⟩
  have inv : restrict s K e.symm ≫ restrict s K e = 𝟙 _ :=
    ball_ext fun k => by rw [coords_comp_restrict, coords_restrict, e.symm_apply_apply]; rfl
  exact fun x => ⟨_, DFunLike.congr_fun (congrArg Hom.algh inv) x⟩

omit [CompleteSpace K] [IsAlgClosed K] in
lemma closed_iso {i : X ⟶ Y} (hi : Closed i) :
    Nonempty (X ≅ closed Y (RingHom.ker i.algh)) :=
  ⟨iso (Ideal.quotientKerAlgEquivOfSurjective hi)⟩

instance : EssentiallySmall.{0} (Space s K) := by
  rw [essentiallySmall_iff]
  let rep : (Σ n : ℕ, Ideal (ball s K (Fin n)).A) → Skeleton (Space s K) :=
    fun w => ⟦closed _ w.2⟧
  refine ⟨small_of_surjective (f := rep) ?_, inferInstance⟩
  rintro ⟨X⟩
  obtain ⟨_, _, h⟩ := X.present_fin
  exact ⟨⟨_, _⟩, (Quotient.sound (closed_iso h)).symm⟩

/-- Points as morphisms. -/
def point {X : Space s K} (x : X.Points) : 𝟙_ (Space s K) ⟶ X := ⟨x⟩

@[simp] theorem point_algh (x : X.Points) :
    (point x).algh = x := rfl

lemma unit_smooth : (𝟙_ (Space s K)).Smooth :=
  fun _ _ _ _ => ⟨toUnit _, Subsingleton.elim ..⟩

lemma Smooth.tensor (a : X.Smooth) (b : Y.Smooth) : (X ⊗ Y).Smooth := by
  intro _ _ i surj sq f
  obtain ⟨g, hg⟩ := a i surj sq (f ≫ fst X Y)
  obtain ⟨h, hh⟩ := b i surj sq (f ≫ snd X Y)
  exact ⟨lift g h, CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, hg]) (by rw [Category.assoc, lift_snd, hh])⟩

end Space

namespace Sm

open MonoidalCategory CartesianMonoidalCategory

variable [CompleteSpace K] [IsAlgClosed K] {X Y Z : Sm s K}

instance : EssentiallySmall.{0} (Sm s K) :=
  essentiallySmall_of_fully_faithful (forget s K)

namespace Products


def terminal : IsTerminal (⟨_, Space.unit_smooth⟩ : Sm s K) :=
  .ofUniqueHom (fun X => ⟨toUnit X.toSpace⟩)
    (fun _ _ => under_ext (Subsingleton.elim ..))

def product (X Y : Sm s K) : LimitCone (pair X Y) :=
  let W : Sm s K := ⟨_, Space.Smooth.tensor X.smooth Y.smooth⟩
  ⟨BinaryFan.mk (P := W) ⟨fst X.toSpace Y.toSpace⟩ ⟨snd X.toSpace Y.toSpace⟩,
    BinaryFan.IsLimit.mk _ (fun f g => ⟨lift f.under g.under⟩)
      (fun _ _ => under_ext (lift_fst ..))
      (fun _ _ => under_ext (lift_snd ..))
      (fun f g _ h k => under_ext (CartesianMonoidalCategory.hom_ext _ _
        ((congrArg Hom.under h).trans (lift_fst f.under g.under).symm)
        ((congrArg Hom.under k).trans (lift_snd f.under g.under).symm)))⟩

end Products

instance : CartesianMonoidalCategory (Sm s K) :=
  let c : CartesianMonoidalCategory (Sm s K) :=
    .ofChosenFiniteProducts ⟨_, Products.terminal⟩ Products.product
  { c with
    tensorUnit := ⟨_, Space.unit_smooth⟩
    tensorObj X Y := ⟨X.toSpace ⊗ Y.toSpace, Space.Smooth.tensor X.smooth Y.smooth⟩
  }

instance : BraidedCategory (Sm s K) := .ofCartesianMonoidalCategory

lemma tensor_space (X Y : Sm s K) :
    (X ⊗ Y).toSpace = X.toSpace ⊗ Y.toSpace := rfl
lemma unit_space :
    (𝟙_ (Sm s K)).toSpace = 𝟙_ (Space s K) := rfl

lemma fst_under (X Y : Sm s K) : (fst X Y).under = fst X.toSpace Y.toSpace := rfl
lemma snd_under (X Y : Sm s K) : (snd X Y).under = snd X.toSpace Y.toSpace := rfl
lemma lift_under (f : Z ⟶ X) (g : Z ⟶ Y) :
    (lift f g).under = lift f.under g.under := rfl
lemma toUnit_under (X : Sm s K) : (toUnit X).under = toUnit X.toSpace := rfl

def point (x : X.Points) : 𝟙_ (Sm s K) ⟶ X := ⟨Space.point x⟩

@[simp] lemma point_under (x : X.Points) : (point x).under = Space.point x := rfl

end Sm

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids
