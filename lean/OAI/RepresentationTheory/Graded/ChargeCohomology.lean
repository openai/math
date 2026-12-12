import OAI.RepresentationTheory.Graded.ChargedSystems
import OAI.RepresentationTheory.Graded.TopClass

/-!
Dilation actions, products and unit classes on the cohomology of truncated charge systems.
-/

namespace OAI.RepresentationTheory.Graded.ChargeTruncation

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct Classical

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open Category MonoidalCategory

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {x y z a b : J} {L : SlotSystem J}
  {G : Type} [Group G] {S : DilationGroup G} {X : ChargedSystem.Doubled L S.O}

abbrev pairDilationGroup (L : SlotSystem J) (S : DilationGroup G) (x : J) :=
  (L.dilationGroup S x).prod (L.dilationGroup S x)

structure BoundedSystem (S : DilationGroup G) (X : ChargedSystem.Doubled L S.O) : Prop where
  boundedBelow (x : J) : BoundedBelow (X.obj x false).cx 0
  compatibleAction (x : J) (i : Bool) : (pairDilationGroup L S x).CompatibleAction (X.obj x i).cx (X.act x i)

namespace TruncationMaps

section
variable {A B C D : Cochain}

abbrev Injective (f : A ⟶ B) := Function.Injective (chainMap f)

theorem cancel {p q : A ⟶ B} {f : B ⟶ C} (i : Injective f)
    (h : p ≫ f = q ≫ f) : p = q :=
  CochainMap.eq_of_apply_eq (fun x => i (congrArg (fun r => chainMap r x) h))

theorem coordinateEquiv {f : A ⟶ C} {g : B ⟶ D} (i : Injective f) (j : Injective g) :
    Injective (f ⊗ₘ g) :=
  tensor_inj i j

private theorem lifted {f : A ⟶ C} {g : B ⟶ C} (i : Injective g)
    (l : ∀ x : A, chainMap f x ∈ (chainMap g).range) :
    ∃ r, r ≫ g = f := by
  obtain ⟨p, hp⟩ := pseudo_inv (chainMap g)
  have e : chainMap g ∘ₗ (p ∘ₗ chainMap f) = chainMap f :=
    LinearMap.ext fun x => hp _ (l x)
  have s : ChainCompatible A.cx B.cx (p ∘ₗ chainMap f) :=
    (chainCompatible_map g).cancel_left i (by rw [e]; exact chainCompatible_map f)
  exact ⟨s.map, CochainMap.eq_of_apply_eq (fun x => hp _ (l x))⟩

end

variable (h : BoundedSystem S X) (d : ℤ)

def obj (_h : BoundedSystem S X) (d : ℤ) (x : J) : Bool → Cochain
  | false => X.obj x false
  | true => Cochain.bundle (cx (X.obj x true).cx d)

def componentInclusion (x : J) : (i : Bool) → obj h d x i ⟶ X.obj x i
  | false => 𝟙 _
  | true => (into (X.obj x true).cx d).map

theorem injective (x : J) (i : Bool) : Injective (componentInclusion h d x i) := by
  cases i
  · exact Function.injective_id
  · exact Submodule.subtype_injective _

def map {f : x ⟶ y} (hf : Active f) :
    (i : Bool) → obj h d x i ⟶ obj h d y i
  | false => X.map hf false
  | true => (liftMap_chainCompatible (chainCompatible_map (X.map hf true)) d).map

@[reassoc]
theorem map_componentInclusion {f : x ⟶ y} (hf : Active f) (i : Bool) :
    map h d hf i ≫ componentInclusion h d y i = componentInclusion h d x i ≫ X.map hf i := by
  cases i <;> exact CochainMap.eq_of_apply_eq (fun _ => rfl)

private theorem lift_split {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (w : ChargeSplit i j k) :
    ∃ r, r ≫ (componentInclusion h d a j ⊗ₘ componentInclusion h d b k) =
      componentInclusion h d x i ≫ X.split c w := by
  cases w with
  | unmarked =>
    refine ⟨X.split c .unmarked, ?_⟩
    change _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _ ≫ _
    set_option backward.isDefEq.respectTransparency false in rw [id_tensorHom_id, comp_id, id_comp]
  | left =>
    apply lifted (coordinateEquiv (injective ..) (injective ..))
    intro t
    change ↥(truncation (X.obj x true).cx d) at t
    exact left_range (h.boundedBelow b)
      (map_mem (chainCompatible_map (X.split c .left)) t.property)
  | right =>
    apply lifted (coordinateEquiv (injective ..) (injective ..))
    intro t
    change ↥(truncation (X.obj x true).cx d) at t
    exact right_range (h.boundedBelow a)
      (map_mem (chainCompatible_map (X.split c .right)) t.property)

def split {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (w : ChargeSplit i j k) :
    obj h d x i ⟶ obj h d a j ⊗ obj h d b k :=
  (lift_split h d c w).choose

@[reassoc]
theorem split_componentInclusion {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (w : ChargeSplit i j k) :
    split h d c w ≫ (componentInclusion h d a j ⊗ₘ componentInclusion h d b k) =
      componentInclusion h d x i ≫ X.split c w :=
  (lift_split h d c w).choose_spec

def action (x : J) : (i : Bool) → RationalRep (doubles S.O (L.slotsAt x)) (obj h d x i)
  | false => X.act x false
  | true => act (h.compatibleAction x true) d

theorem componentInclusion_maps (x : J) (i : Bool) :
    (action h d x i).Intertwines (X.act x i) (chainMap (componentInclusion h d x i)) := by
  cases i <;> intro g t <;> rfl

theorem intertwinesAlong {f : x ⟶ y} (hf : Active f) (i : Bool) :
    IntertwinesAlong (L.pull2 hf) (action h d x i) (action h d y i)
      (chainMap (map h d hf i)) := by
  intro g t
  apply injective h d y i
  have m (v) : chainMap (componentInclusion h d y i) (chainMap (map h d hf i) v) =
      chainMap (X.map hf i) (chainMap (componentInclusion h d x i) v) :=
    congrArg (fun r => chainMap r v) (map_componentInclusion h d hf i)
  rw [m, componentInclusion_maps h d x i _ _, componentInclusion_maps h d y i _ _, m,
      X.act_map hf i g _]

theorem equivariant {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (w : ChargeSplit i j k) (g) (t) :
    chainMap (split h d c w) (action h d x i g t) =
      TensorProduct.map (action h d a j (L.part2 c.fst g))
        (action h d b k (L.part2 c.snd g)) (chainMap (split h d c w) t) := by
  apply tensor_inj (injective h d a j) (injective h d b k)
  have m (v) :
      TensorProduct.map (chainMap (componentInclusion h d a j))
        (chainMap (componentInclusion h d b k))
      (chainMap (split h d c w) v) =
      chainMap (X.split c w) (chainMap (componentInclusion h d x i) v) :=
    congrArg (fun r => chainMap r v) (split_componentInclusion h d c w)
  have r (y : J) (l : Bool) (u) :
      chainMap (componentInclusion h d y l) ∘ₗ action h d y l u =
        X.act y l u ∘ₗ chainMap (componentInclusion h d y l) :=
    LinearMap.ext fun v => componentInclusion_maps h d y l u v
  let ga := L.part2 c.fst g
  let gb := L.part2 c.snd g
  let z := chainMap (split h d c w) t
  have E :=
    TensorProduct.map_map (chainMap (componentInclusion h d a j))
      (chainMap (componentInclusion h d b k))
    (action h d a j ga) (action h d b k gb) z
  rw [r a j ga, r b k gb] at E
  have E' := TensorProduct.map_map (X.act a j ga) (X.act b k gb)
    (chainMap (componentInclusion h d a j)) (chainMap (componentInclusion h d b k)) z
  refine (m _).trans ((congrArg (chainMap (X.split c w))
        (componentInclusion_maps h d x i g t)).trans ?_)
  exact (X.act_split c w g _).trans
    ((congrArg (TensorProduct.map (X.act a j ga) (X.act b k gb)) (m t).symm).trans
      (E'.trans E.symm))

def unit {x : J} (hx : IsEmpty (Slot x)) :
    obj h d x false ⟶ 𝟙_ Cochain :=
  componentInclusion h d x false ≫ X.unit hx

end TruncationMaps
open TruncationMaps

set_option backward.isDefEq.respectTransparency false in
def truncateChart (h : BoundedSystem S X) (d : ℤ) : ChargedSystem.Doubled L S.O where
  obj := obj h d
  map hf := map h d hf
  map_id x i :=
    cancel (injective h d x i) (by rw [map_componentInclusion, X.map_id, comp_id, id_comp])
  map_comp hf hg i :=
    cancel (injective h d _ i) (by rw [map_componentInclusion, assoc, map_componentInclusion, map_componentInclusion_assoc, X.map_comp hf hg])
  unit := unit h d
  split_empty {x} hx := ⟨fun _ _ => injective h d x true ((X.split_empty hx).allEq _ _)⟩
  split c := split h d c
  natural cx cy hf hl hr el er _ _ _ w :=
    cancel (coordinateEquiv (injective h d _ _) (injective h d _ _)) (by
      simp only [Category.assoc]
      rw [split_componentInclusion, map_componentInclusion_assoc, tensorHom_comp_tensorHom,
        map_componentInclusion, map_componentInclusion, ←tensorHom_comp_tensorHom, split_componentInclusion_assoc,
        X.natural cx cy hf hl hr el er])
  flip c _ _ _ w :=
    cancel (coordinateEquiv (injective h d _ _) (injective h d _ _)) (by
      rw [assoc, split_componentInclusion, ←BraidedCategory.braiding_naturality,
        split_componentInclusion_assoc, X.flip c w])
  cons {x e p q} c eq he i :=
    cancel (coordinateEquiv (show Injective (𝟙 (𝟙_ Cochain)) from Function.injective_id) (injective h d x i)) (by
      rw [assoc, whiskerRight_comp_tensorHom, comp_id, TruncationMaps.unit,
        ←tensorHom_comp_whiskerRight, split_componentInclusion_assoc,
        X.cons c eq he, leftUnitor_inv_naturality, id_tensorHom])
  coassoc c e f g e₁ e₂ e₃ _ _ _ _ _ _ wc we wf wg :=
    cancel (coordinateEquiv (injective h d _ _) (coordinateEquiv (injective h d _ _) (injective h d _ _))) (by
      simp only [Category.assoc]
      rw [←associator_naturality, whiskerRight_comp_tensorHom_assoc,
        whiskerLeft_comp_tensorHom, split_componentInclusion, split_componentInclusion,
        ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft,
        split_componentInclusion_assoc, split_componentInclusion_assoc,
        X.coassoc c e f g e₁ e₂ e₃ wc we wf wg])
  act := action h d
  act_map := intertwinesAlong h d
  act_split := equivariant h d

theorem boundedSystem_truncateChart (h : BoundedSystem S X) (d : ℤ) :
    BoundedSystem S (truncateChart h d) where
  boundedBelow x := h.boundedBelow x
  compatibleAction x i := by
    cases i
    · exact h.compatibleAction x false
    · exact compatibleAction (h.compatibleAction x true) d

def inclusion (h : BoundedSystem S X) (d : ℤ) :
    ChargedSystem.Doubled.Hom (truncateChart h d) X where
  app := componentInclusion h d
  natural := map_componentInclusion h d
  unit _ := rfl
  split c _ _ _ w := (split_componentInclusion h d c w).symm
  equi := componentInclusion_maps h d

namespace TruncationMaps

variable {d e : ℤ} (h : BoundedSystem S X)

def restriction (l : d ≤ e) (x : J) :
    (i : Bool) → (truncateChart h d).obj x i ⟶ (truncateChart h e).obj x i
  | false => 𝟙 _
  | true => (up_chainCompatible (X.obj x true).cx l).map

@[reassoc]
theorem restriction_inclusion (l : d ≤ e) (x : J) (i : Bool) :
    restriction h l x i ≫ (inclusion h e).app x i = (inclusion h d).app x i := by
  cases i <;> exact CochainMap.eq_of_apply_eq (fun _ => rfl)

end TruncationMaps

theorem inclusion_injective (h : BoundedSystem S X) (d : ℤ) (x : J) (i : Bool) :
    Injective ((inclusion h d).app x i) :=
  injective h d x i

set_option backward.isDefEq.respectTransparency false in
def shiftGrading (h : BoundedSystem S X) {d e : ℤ} (l : d ≤ e) :
    ChargedSystem.Doubled.Hom (truncateChart h d) (truncateChart h e) where
  app := restriction h l
  natural hf i :=
    cancel (inclusion_injective h e _ _) (by
      rw [assoc, restriction_inclusion, (inclusion h d).natural, assoc, (inclusion h e).natural, restriction_inclusion_assoc])
  unit _ := CochainMap.eq_of_apply_eq (fun _ => rfl)
  split c _ _ _ w :=
    cancel (coordinateEquiv (inclusion_injective h e _ _) (inclusion_injective h e _ _)) (by
      simp only [Category.assoc]
      rw [←(inclusion h e).split, restriction_inclusion_assoc, tensorHom_comp_tensorHom,
        restriction_inclusion, restriction_inclusion, (inclusion h d).split])
  equi x i := by
    cases i
    · intro; exact fun _ => rfl
    · exact up_maps (h.compatibleAction x true) l

end

end OAI.RepresentationTheory.Graded.ChargeTruncation

namespace OAI.RepresentationTheory.Graded.ChargeTruncation

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct Classical

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open Category MonoidalCategory

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {x y z a b : J} {L : SlotSystem J}
  {G : Type} [Group G] {S : DilationGroup G} {X : ChargedSystem.Doubled L S.O}

namespace OnCohomology

abbrev cohomology (A : Cochain) := Cohomology A.cx

section
variable {A B C D : Cochain}

abbrev inducedMap (f : A ⟶ B) : cohomology A →ₗ[ℂ] cohomology B :=
  (chainCompatible_map f).co

theorem run_comp (f : A ⟶ B) (g : B ⟶ C) (t : cohomology A) :
    inducedMap (f ≫ g) t = inducedMap g (inducedMap f t) :=
  ChainCompatible.co_comp (chainCompatible_map g) (chainCompatible_map f) t

theorem run_id (t : cohomology A) : inducedMap (𝟙 A) t = t :=
  ChainCompatible.co_id t

abbrev kunnethInv (A B : Cochain) : cohomology (A ⊗ B) →ₗ[ℂ] cohomology A ⊗[ℂ] cohomology B :=
  ChargeTruncation.kunnethInv A.cx B.cx

abbrev kunneth (A B : Cochain) : cohomology A ⊗[ℂ] cohomology B ≃ₗ[ℂ] cohomology (A ⊗ B) :=
  ChargeTruncation.kunneth A.cx B.cx

theorem kunneth_classOf {x : A} {y : B} (z : A.cx.d x = 0) (w : B.cx.d y = 0) :
    OnCohomology.kunneth A B (classOf A.cx x z ⊗ₜ[ℂ] classOf B.cx y w) =
      classOf (A ⊗ B).cx (x ⊗ₜ[ℂ] y) ((pair_tmul A.cx B.cx).cycle z w) := rfl

theorem sep_kunneth (t : cohomology A ⊗[ℂ] cohomology B) :
    OnCohomology.kunnethInv A B (OnCohomology.kunneth A B t) = t :=
  (OnCohomology.kunneth _ _).symm_apply_apply t

theorem sep_map (f : A ⟶ C) (g : B ⟶ D) (t : cohomology (A ⊗ B)) :
    OnCohomology.kunnethInv C D (inducedMap (f ⊗ₘ g) t) =
      TensorProduct.map (inducedMap f) (inducedMap g) (OnCohomology.kunnethInv A B t) :=
  kunnethInv_natural (chainCompatible_map f) (chainCompatible_map g) t

theorem sep_left (f : A ⟶ C) (t : cohomology (A ⊗ B)) :
    OnCohomology.kunnethInv C B (inducedMap (f ▷ B) t) =
      TensorProduct.map (inducedMap f) LinearMap.id (OnCohomology.kunnethInv A B t) := by
  rw [← tensorHom_id, sep_map, show inducedMap (𝟙 B) = LinearMap.id from
    LinearMap.ext run_id]

theorem sep_right (g : B ⟶ D) (t : cohomology (A ⊗ B)) :
    OnCohomology.kunnethInv A D (inducedMap (A ◁ g) t) =
      TensorProduct.map LinearMap.id (inducedMap g) (OnCohomology.kunnethInv A B t) := by
  rw [← id_tensorHom, sep_map, show inducedMap (𝟙 A) = LinearMap.id from
    LinearMap.ext run_id]

private theorem run_assoc (x : cohomology A) (y : cohomology B) (z : cohomology C) :
    inducedMap (α_ A B C).hom
      (OnCohomology.kunneth (A ⊗ B) C (OnCohomology.kunneth A B (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      OnCohomology.kunneth A (B ⊗ C) (x ⊗ₜ[ℂ] OnCohomology.kunneth B C (y ⊗ₜ[ℂ] z)) := by
  obtain ⟨_, _, rfl⟩ := rep x
  obtain ⟨_, _, rfl⟩ := rep y
  obtain ⟨_, _, rfl⟩ := rep z
  rfl

theorem sep_assoc (t : cohomology ((A ⊗ B) ⊗ C)) :
    TensorProduct.assoc ℂ _ _ _
      (TensorProduct.map (OnCohomology.kunnethInv A B) LinearMap.id
          (OnCohomology.kunnethInv (A ⊗ B) C t)) =
      TensorProduct.map LinearMap.id (OnCohomology.kunnethInv B C)
        (OnCohomology.kunnethInv A (B ⊗ C) (inducedMap (α_ A B C).hom t)) := by
  obtain ⟨t, rfl⟩ := (OnCohomology.kunneth (A ⊗ B) C).surjective t
  induction t with
  | add => simp only [map_add, *]
  | tmul x z =>
    obtain ⟨t, rfl⟩ := (OnCohomology.kunneth A B).surjective x
    induction t with
    | add => simp only [map_add, TensorProduct.add_tmul, *]
    | tmul =>
      rw [sep_kunneth, TensorProduct.map_tmul, sep_kunneth,
        TensorProduct.assoc_tmul, run_assoc,
        sep_kunneth, TensorProduct.map_tmul, sep_kunneth]
      rfl

/-- Canonical unit class. -/
def unitClass : cohomology (𝟙_ Cochain) :=
  classOf (𝟙_ Cochain).cx (1 : ℂ) rfl

theorem sep_unitor (x : cohomology A) :
    OnCohomology.kunnethInv (𝟙_ Cochain) A (inducedMap (λ_ A).inv x) = unitClass ⊗ₜ[ℂ] x := by
  obtain ⟨x, z, rfl⟩ := rep x
  exact sep_kunneth (A := 𝟙_ Cochain) (B := A) (unitClass ⊗ₜ[ℂ] classOf A.cx x z)

/-- Supported in even degrees. -/
abbrev EvenCohomology (A : Cochain) :=
  SupportedIn (cohomologyGrading A.cx) (fun i => sign ℂ i = 1)

private theorem no_cross (e : EvenCohomology B)
    {y : cohomology B} {j : Degree} (hy : y ∈ (cohomologyGrading B.cx).component j) (ny : y ≠ 0)
    (i : Degree) : koszulSign i j = 1 := by
  rw [koszulSign_comm, koszulSign, zpow_mul]
  change (sign ℂ j)^i.1 = 1
  rw [e hy ny, one_zpow]

theorem sep_braid (e : EvenCohomology A ∨ EvenCohomology B) (t : cohomology (A ⊗ B)) :
    OnCohomology.kunnethInv B A (inducedMap (β_ A B).hom t) =
      TensorProduct.comm ℂ _ _ (OnCohomology.kunnethInv A B t) := by
  obtain ⟨t, rfl⟩ := (OnCohomology.kunneth A B).surjective t
  induction t with
  | add => simp only [map_add, *]
  | tmul x y =>
    induction x using (cohomologyGrading A.cx).induction with
    | A => simp only [TensorProduct.add_tmul,map_add, *]
    | H i x hx =>
      induction y using (cohomologyGrading B.cx).induction with
      | A => simp only [TensorProduct.tmul_add,map_add, *]
      | H j y hy =>
        by_cases bx : x = 0
        · simp [bx]
        by_cases by' : y = 0
        · simp [by']
        have ex : koszulSign i j = 1 := by
          rcases e with e|e
          · rw [koszulSign_comm]; exact no_cross e hx bx j
          · exact no_cross e hy by' i
        obtain ⟨u, hu, zu, rfl⟩ := rep_degree hx
        obtain ⟨v, hv, zv, rfl⟩ := rep_degree hy
        rw [sep_kunneth, TensorProduct.comm_tmul]
        apply Eq.trans _ (sep_kunneth _)
        apply congrArg (OnCohomology.kunnethInv B A)
        have t' : chainMap (β_ A B).hom (u ⊗ₜ[ℂ] v) = v ⊗ₜ[ℂ] u := by
          exact (Tensor.symmH_eq A B hu hv).trans (by rw [ex, one_smul]; rfl)
        rw [OnCohomology.kunneth_classOf, OnCohomology.kunneth_classOf]
        exact classOf_congr t'

end

section
variable (W : ChargedSystem J)

abbrev atMap {f : x ⟶ y} (hf : Active f) (i : Bool) :=
  inducedMap (W.map hf i)

abbrev splitMap {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) {i j k} (w : ChargeSplit i j k) :=
  OnCohomology.kunnethInv (W.obj a j) (W.obj b k) ∘ₗ inducedMap (W.split c w)

theorem fork_grade {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) {i j k} (w : ChargeSplit i j k) :
    Graded.PreservesDegree (cohomologyGrading (W.obj x i).cx)
      (tensorL (cohomologyGrading (W.obj a j).cx) (cohomologyGrading (W.obj b k).cx))
      (splitMap W c w) :=
  (kunnethInv_chainCompatible _ _).grade.comp (chainCompatible_map (W.split c w)).graded_co

theorem natural {a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
    (cx : Cuts p q) (cy : Cuts p' q')
    (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r)
    {i j k} (w : ChargeSplit i j k) (t) :
    splitMap W cy w (atMap W hf i t) =
      TensorProduct.map (atMap W hl j) (atMap W hr k) (splitMap W cx w t) := by
  unfold splitMap atMap
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← run_comp,
    W.natural cx cy hf hl hr el er, run_comp, sep_map]

theorem flip {p : x ⟶ a} {q : x ⟶ b}
    (even : ∀ x, EvenCohomology (W.obj x false))
    (c : Cuts p q) {i j k} (w : ChargeSplit i j k) (t) :
    splitMap W c.flip w.swap t = TensorProduct.comm ℂ _ _ (splitMap W c w t) := by
  rw [splitMap, splitMap, LinearMap.comp_apply, LinearMap.comp_apply,
    W.flip c w, run_comp]
  apply sep_braid
  cases w with
  | unmarked => exact .inl (even a)
  | left => exact .inr (even b)
  | right => exact .inl (even a)

theorem cons {e : J} {p : x ⟶ e} {q : x ⟶ x} (c : Cuts p q)
    (eq : q = 𝟙 x) (he : IsEmpty (Slot e)) (i : Bool) (t) :
    TensorProduct.map (inducedMap (W.unit he)) LinearMap.id (splitMap W c (.nil i) t) =
      unitClass ⊗ₜ[ℂ] t := by
  rw [splitMap, LinearMap.comp_apply, ←sep_left, ←run_comp, W.cons c eq he, sep_unitor]

theorem coassoc {c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
    {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
    (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
    (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h)
    {o a₀ b₀ c₀ ab₀ bc₀}
    (wd : ChargeSplit ab₀ a₀ b₀) (we : ChargeSplit bc₀ b₀ c₀)
    (wf : ChargeSplit o ab₀ c₀) (wg : ChargeSplit o a₀ bc₀) (t) :
    TensorProduct.assoc ℂ _ _ _
      (TensorProduct.map (splitMap W d wd) LinearMap.id (splitMap W f wf t)) =
      TensorProduct.map LinearMap.id (splitMap W e we) (splitMap W g wg t) := by
  have z := congrArg
    (fun m : W.obj x o ⟶ W.obj a a₀ ⊗ (W.obj b b₀ ⊗ W.obj c c₀) =>
      TensorProduct.map LinearMap.id (OnCohomology.kunnethInv (W.obj b b₀) (W.obj c c₀))
        (OnCohomology.kunnethInv (W.obj a a₀) (W.obj b b₀ ⊗ W.obj c c₀) (inducedMap m t)))
    (W.coassoc d e f g e₁ e₂ e₃ wd we wf wg)
  rw [run_comp, run_comp, run_comp, ←sep_assoc, sep_left, sep_right,
    TensorProduct.map_map, TensorProduct.map_map] at z
  exact z

end

/-! ## Naturality on `ChargedSystem` homomorphisms -/

theorem square {W W' : ChargedSystem J} (h : W.Hom W')
    {f : x ⟶ y} (hf : Active f) (i : Bool) (t) :
    inducedMap (h.app y i) (atMap W hf i t) = atMap W' hf i (inducedMap (h.app x i) t) := by
  unfold atMap
  rw [← run_comp, h.natural, run_comp]

theorem squareFork {W W' : ChargedSystem J} (h : W.Hom W')
    {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) {i j k} (w : ChargeSplit i j k) (t) :
    TensorProduct.map (inducedMap (h.app a j)) (inducedMap (h.app b k)) (splitMap W c w t) =
      splitMap W' c w (inducedMap (h.app x i) t) := by
  rw [splitMap, splitMap, LinearMap.comp_apply, LinearMap.comp_apply,
    ← sep_map, ← run_comp, ← h.split c w, run_comp]

/-! ## Actions -/

section
variable {G' : Type} [Group G'] {S' : DilationGroup G'}
  {A B : Cochain} {α : RationalRep S.O A} {β : RationalRep S'.O B}

theorem run_action (f : A ⟶ B)
    (h : S.CompatibleAction A.cx α) (k : S'.CompatibleAction B.cx β)
    (g : G) (u : G') (e : ∀ x, chainMap f (α g x) = β u (chainMap f x))
    (t : cohomology A) :
    inducedMap f (coAct h g t) = coAct k u (inducedMap f t) := by
  obtain ⟨x, z, rfl⟩ := rep t
  unfold inducedMap
  rw [coAct_classOf, ChainCompatible.co_classOf, ChainCompatible.co_classOf, coAct_classOf]
  exact classOf_congr (e x)

theorem outerCompatibleAction (h : S.CompatibleAction A.cx α) (k : S'.CompatibleAction B.cx β) :
    (S.prod S').CompatibleAction (A ⊗ B).cx (α.outer β) :=
  (h.intertwinesAlong (DilationGroup.DilationMap.fst S S')).tensor
    (k.intertwinesAlong (DilationGroup.DilationMap.snd S S'))

private theorem kunneth_action (h : S.CompatibleAction A.cx α) (k : S'.CompatibleAction B.cx β)
    (g : G) (u : G') (t : cohomology A ⊗[ℂ] cohomology B) :
    coAct (outerCompatibleAction h k) (g, u) (OnCohomology.kunneth A B t) =
      OnCohomology.kunneth A B (TensorProduct.map (coAct h g) (coAct k u) t) := by
  induction t with
  | add => simp only [map_add, *]
  | tmul x y =>
    obtain ⟨_, _, rfl⟩ := rep x
    obtain ⟨_, _, rfl⟩ := rep y
    rw [TensorProduct.map_tmul, OnCohomology.kunneth_classOf, coAct_classOf h, coAct_classOf k,
        OnCohomology.kunneth_classOf]
    erw [coAct_classOf (outerCompatibleAction h k)]
    exact classOf_congr (RationalRep.outer_tmul ..)

theorem sep_action (h : S.CompatibleAction A.cx α) (k : S'.CompatibleAction B.cx β)
    (g : G) (u : G') (t : cohomology (A ⊗ B)) :
    OnCohomology.kunnethInv A B (coAct (outerCompatibleAction h k) (g, u) t) =
      TensorProduct.map (coAct h g) (coAct k u) (OnCohomology.kunnethInv A B t) := by
  obtain ⟨t, rfl⟩ := (OnCohomology.kunneth A B).surjective t
  rw [kunneth_action, sep_kunneth, sep_kunneth]

end

variable (h : BoundedSystem S X)

abbrev cohomologyAction (x : J) (i : Bool) := coAct (h.compatibleAction x i)

theorem atMap_action {f : x ⟶ y} (hf : Active f) (i : Bool) (g t) :
    atMap X.toChargedSystem hf i (cohomologyAction h x i (L.pull2 hf g) t) =
      cohomologyAction h y i g (atMap X.toChargedSystem hf i t) :=
  run_action _ _ _ _ _ (X.act_map hf i g) t

theorem fork_action {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) {i j k} (w : ChargeSplit i j k) (g t) :
    splitMap X.toChargedSystem c w (cohomologyAction h x i g t) =
      TensorProduct.map
        (cohomologyAction h a j (L.part2 c.fst g)) (cohomologyAction h b k (L.part2 c.snd g))
        (splitMap X.toChargedSystem c w t) := by
  have e := run_action (X.split c w) (h.compatibleAction x i)
    (outerCompatibleAction (h.compatibleAction a j) (h.compatibleAction b k)) g (L.part2 c.fst g, L.part2 c.snd g)
    (X.act_split c w g) t
  exact (congrArg (OnCohomology.kunnethInv (X.obj a j) (X.obj b k)) e).trans
    (sep_action (h.compatibleAction a j) (h.compatibleAction b k) _ _ _)

end OnCohomology

end

end OAI.RepresentationTheory.Graded.ChargeTruncation

namespace OAI.RepresentationTheory.Graded.ChargeTruncation

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct Classical

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open Category MonoidalCategory

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {x y z a b : J} {L : SlotSystem J}
  {G : Type} [Group G] {S : DilationGroup G} {X : ChargedSystem.Doubled L S.O}

open OnCohomology

structure UnmarkedCoordinates (S : DilationGroup G) (X : ChargedSystem.Doubled L S.O) where
  boundedSystem : BoundedSystem S X
  coordinateMap (x : J) : (L.dilationGroup S x).O →ₗ[ℂ] X.obj x false
  quasiIso (x : J) :
    QuasiIso (L.dilationGroup S x).coordDG.toComplex (X.obj x false).cx (coordinateMap x)
  equivariant (x : J) :
    (L.dilationGroup S x).regular.twoSided.Intertwines (X.act x false) (coordinateMap x)
  natural {x y : J} {f : x ⟶ y} (hf : Active f)
      (φ : (L.dilationGroup S x).O) (ψ : (L.dilationGroup S y).O)
      (e : ∀ g, ev g ψ = ev (L.pull hf g) φ) :
    chainMap (X.map hf false) (coordinateMap x φ) = coordinateMap y ψ
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
      (c : Cuts p q) (φ : (L.dilationGroup S x).O)
      (α : (L.dilationGroup S a).O) (β : (L.dilationGroup S b).O)
      (e : ∀ g, ev g φ = ev (L.part c.fst g) α * ev (L.part c.snd g) β) :
    chainMap (X.split c .unmarked) (coordinateMap x φ) = coordinateMap a α ⊗ₜ[ℂ] coordinateMap b β

private theorem bijective_extendClass_of_zero_d {V : Type} [AddCommGroup V] [Module ℂ V]
    (C : Complex ℂ V) (z : ∀ x, C.d x = 0) : Function.Bijective (extendClass C) := by
  constructor
  · intro x y e
    rw [extendClass_eq (z x), extendClass_eq (z y)] at e
    obtain ⟨w, d⟩ := (classOf_eq _ _).mp e
    rw [z] at d
    exact sub_eq_zero.mp d.symm
  · intro t
    obtain ⟨x, _, rfl⟩ := rep t
    exact ⟨x, extendClass_eq _⟩

private def unitCohomologyEquiv : ℂ ≃ₗ[ℂ] cohomology (𝟙_ Cochain) :=
  LinearEquiv.ofBijective _ (bijective_extendClass_of_zero_d (𝟙_ Cochain).cx fun _ => rfl)

private theorem unitCohomologyEquiv_one : unitCohomologyEquiv 1 = unitClass :=
  extendClass_eq _

theorem unitClass_cancel {V : Type} [AddCommGroup V] [Module ℂ V]
    {v w : V} (e : unitClass ⊗ₜ[ℂ] v = unitClass ⊗ₜ[ℂ] w) :
    v = w := by
  have h := congrArg
    (fun s => TensorProduct.lid ℂ V
      (TensorProduct.map unitCohomologyEquiv.symm.toLinearMap LinearMap.id s)) e
  simpa [← unitCohomologyEquiv_one] using h

namespace UnmarkedCoordinates

variable (s : UnmarkedCoordinates S X)

def coordinateEquiv (x : J) : (L.dilationGroup S x).O ≃ₗ[ℂ] cohomology (X.obj x false) :=
  LinearEquiv.ofBijective
    ((s.quasiIso x).chainCompatible.co ∘ₗ extendClass (L.dilationGroup S x).coordDG.toComplex)
    ((s.quasiIso x).bij_co.comp (bijective_extendClass_of_zero_d _ fun _ => rfl))

theorem cycle (x : J) (φ) :
    (X.obj x false).cx.d (s.coordinateMap x φ) = 0 :=
  ((s.quasiIso x).chainCompatible.d φ).symm.trans (map_zero _)

set_option maxHeartbeats 1200000 in
theorem coordinateEquiv_eq (x : J) (φ) :
    s.coordinateEquiv x φ = classOf (X.obj x false).cx (s.coordinateMap x φ) (s.cycle x φ) := by
  change (s.quasiIso x).chainCompatible.co (extendClass _ φ) = _
  erw [extendClass_eq (by rfl), ChainCompatible.co_classOf]

theorem coordinateEquiv_grade (x : J) :
    Graded.PreservesDegree (L.dilationGroup S x).levels (cohomologyGrading (X.obj x false).cx)
      (s.coordinateEquiv x).toLinearMap := by
  intro i φ h
  rw [LinearEquiv.coe_coe, coordinateEquiv_eq]
  exact classOf_degree _ ((s.quasiIso x).chainCompatible.grade h)

theorem coordinateEquiv_map {f : x ⟶ y} (hf : Active f)
    (φ : (L.dilationGroup S x).O) (ψ : (L.dilationGroup S y).O)
    (e : ∀ g, ev g ψ = ev (L.pull hf g) φ) :
    atMap X.toChargedSystem hf false (s.coordinateEquiv x φ) = s.coordinateEquiv y ψ := by
  rw [coordinateEquiv_eq, coordinateEquiv_eq]
  exact classOf_congr (s.natural hf φ ψ e)

theorem coordinateEquiv_act (x : J) (g φ) :
    s.coordinateEquiv x ((L.dilationGroup S x).regular.twoSided g φ) =
      cohomologyAction s.boundedSystem x false g (s.coordinateEquiv x φ) := by
  erw [coordinateEquiv_eq, coordinateEquiv_eq, cohomologyAction, coAct_classOf]
  exact classOf_congr (s.equivariant x g φ)

theorem coordinateEquiv_fork {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) (φ : (L.dilationGroup S x).O)
    (α : (L.dilationGroup S a).O) (β : (L.dilationGroup S b).O)
    (e : ∀ g, ev g φ = ev (L.part c.fst g) α * ev (L.part c.snd g) β) :
    splitMap X.toChargedSystem c .unmarked (s.coordinateEquiv x φ) =
      s.coordinateEquiv a α ⊗ₜ[ℂ] s.coordinateEquiv b β := by
  rw [splitMap, LinearMap.comp_apply, coordinateEquiv_eq, coordinateEquiv_eq, coordinateEquiv_eq]
  refine Eq.trans ?_ (sep_kunneth _)
  apply congrArg (OnCohomology.kunnethInv _ _)
  rw [OnCohomology.kunneth_classOf]
  exact classOf_congr (s.split c φ α β e)

def evaluateUnit (x : J) : cohomology (X.obj x false) →ₗ[ℂ] ℂ :=
  (ev 1).toLinearMap ∘ₗ (s.coordinateEquiv x).symm.toLinearMap

theorem evaluateUnit_coordinateEquiv (x : J) (φ) :
    s.evaluateUnit x (s.coordinateEquiv x φ) = ev 1 φ := by
  simp [evaluateUnit]

include s in
theorem coordinateEquiv_within (x : J) :
    SupportedIn (cohomologyGrading (X.obj x false).cx) (fun i => ∃ n : ℕ, i = loopDegree n) :=
  (L.dilationGroup S x).within.image (s.coordinateEquiv_grade x) (s.coordinateEquiv x).surjective

include s in
theorem evenCohomology (x : J) : EvenCohomology (X.obj x false) :=
  (s.coordinateEquiv_within x).mono (by rintro _ ⟨_, rfl⟩; exact loop_eps _)

include s in
theorem low (x : J) :
    SupportedIn (cohomologyGrading (X.obj x false).cx) (fun i => totalDegree i ≤ 0) :=
  (s.coordinateEquiv_within x).mono (by rintro _ ⟨_, rfl⟩; exact le_of_eq (delta_loop _))

theorem unit_one (hx : IsEmpty (Slot x)) :
    inducedMap (X.unit hx) (s.coordinateEquiv x 1) = unitClass := by
  have c : Cuts (𝟙 x) (𝟙 x) :=
    ⟨Projects.id_mem x, Projects.id_mem x, by ext t; exact isEmptyElim t⟩
  have t := OnCohomology.cons X.toChargedSystem c rfl hx false (s.coordinateEquiv x 1)
  change TensorProduct.map _ _ (splitMap X.toChargedSystem c .unmarked (s.coordinateEquiv x 1)) =
    _ at t
  rw [s.coordinateEquiv_fork c 1 1 1 (by simp), TensorProduct.map_tmul] at t
  have h := congrArg
    (fun r => TensorProduct.rid ℂ _ (TensorProduct.map LinearMap.id (s.evaluateUnit x) r)) t
  simpa [evaluateUnit_coordinateEquiv] using h

/-- Charge-zero tests matching an evaluation at one, valued in any vector space. No graded bound
or differential required of the test. -/
theorem evaluateUnit_matches {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (r : ℂ →ₗ[ℂ] Y) (t : X.obj x false →ₗ[ℂ] Y)
    (h : ∀ φ, t (s.coordinateMap x φ) = r (ev 1 φ)) :
    AgreesAtTop (X.obj x false).cx 0 t (r ∘ₗ s.evaluateUnit x) :=
  AgreesAtTop.of_boundedBelow (s.boundedSystem.boundedBelow x)
    (s.quasiIso x).chainCompatible (s.quasiIso x).bij_co.2 (fun φ _ => by
      rw [LinearMap.comp_apply, ChainCompatible.co_classOf, ← s.coordinateEquiv_eq, s.evaluateUnit_coordinateEquiv, h])

end UnmarkedCoordinates

end

end OAI.RepresentationTheory.Graded.ChargeTruncation
