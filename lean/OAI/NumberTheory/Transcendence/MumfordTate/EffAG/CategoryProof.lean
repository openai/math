module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.CategoryAPI
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GoalOf
import OAI.NumberTheory.Transcendence.Eff.Finite
import OAI.NumberTheory.Transcendence.Eff.MoreTools

/-!
# Proof of the category API

Algorithms for finite categories via explicit finite enumeration.
Also search for isomorphisms and natural transformations, in categories
where arrows are enumerable with semidecidable equality.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open CategoryTheory

@[expose] public def FinsetPrereq : Prop :=
  Can (ALL (ι : Type) [ERep ι], finData ι ⟶ₑ
    (finData (Finset ι) ∧ₑ getE (fun a b : Finset ι => a ≤ b)))

namespace CatProof

/-! ## Isomorphisms -/

lemma isoEq : GoalOf @CatAPI.isoEq := by
  eff_intro' C X Y f g
  rw [Iso.ext_iff]
  eff

@[local effect]
lemma isIso : GoalOf @CatAPI.isIso := by
  eff_intro' C X Y f
  eff_semi_via ∃ g, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y
  · eff
  · exact ⟨IsIso.mk, fun _ => IsIso.out⟩

lemma isoEnum : GoalOf @CatAPI.isoEnum := by
  eff_intro' C X Y
  eff_enum fun f : {f : X ⟶ Y // IsIso f} => @asIso _ _ _ _ f.1 f.2
  · exact fun e => ⟨⟨e.hom, inferInstance⟩, Iso.ext rfl⟩
  · eff
  · eff

lemma inv : GoalOf @CatAPI.inv := by
  eff_intro' C X Y f
  eff_search_eq fun g => f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y
  · intro g
    constructor
    · intro h; rw [← cancel_epi f, h.1]; simp
    · rintro rfl; simp
  · eff
  · eff

/-! ## Natural transformations -/

private abbrev App {J : Type} [SmallCategory J] {C : Type*} [Category* C]
    (F G : J ⥤ C) :=
  {a : ∀ j, F.obj j ⟶ G.obj j //
    ∀ i j (h : i ⟶ j), F.map h ≫ a j = a i ≫ G.map h}

lemma natEq : GoalOf @CatAPI.natEq := by
  eff_intro' C J F G η θ
  rw [NatTrans.ext_iff]
  eff

lemma natEnum : GoalOf @CatAPI.natEnum := by
  eff_intro' C J F G
  eff_enum fun a : App F G => NatTrans.mk a.1 a.2
  · exact fun η => ⟨⟨η.app, @η.naturality⟩, rfl⟩
  · eff
  · eff

/-! ## Finite categories from preorders -/

lemma preorder :
    Can (ALL (J : Type) [Preorder J] [ERep J], finData J ⟶ₑ
      getE (fun i j : J => i ≤ j) ⟶ₑ finCatData J) := by
  eff_intro' J
  eff_have : INPUT i j : J, listAll (i ⟶ j)
  · eff_intro i j
    eff_cases h : i ≤ j
    · eff
    · eff_use [homOfLE h]
      · eff
      · exact fun _ => List.mem_singleton.mpr (Subsingleton.elim ..)
    · eff_use []
      · eff
      · exact fun f => (h (leOfHom f)).elim
  eff

lemma fin : GoalOf @CatAPI.fin := by
  eff_intro n
  eff_apply preorder <;> eff

lemma unit : GoalOf @CatAPI.unit := by
  eff_apply preorder
  · eff
  · eff_intro i j
    eff_true; exact le_rfl

/-! ## Product categories -/

lemma prod : GoalOf @CatAPI.prod := by
  eff_intro' J K
  eff_split
  · eff
  eff_split
  · eff_intro p q
    eff_change finData ((p.1 ⟶ q.1) × (p.2 ⟶ q.2))
    eff
  eff_split
  · eff_intro p
    eff_change getE (𝟙 p.1, 𝟙 p.2)
    eff
  · eff_intro _ _ _ f g
    eff_change getE (f.1 ≫ g.1, f.2 ≫ g.2)
    eff

lemma fst : GoalOf @CatAPI.fst := by
  eff_start
  unfold CategoryTheory.Prod.fst
  eff

lemma sectL : GoalOf @CatAPI.sectL := by
  eff_start
  unfold CategoryTheory.Prod.sectL CategoryTheory.Prod.mkHom
  eff

lemma snd : GoalOf @CatAPI.snd := by
  eff_start
  unfold CategoryTheory.Prod.snd
  eff

lemma sectR : GoalOf @CatAPI.sectR := by
  eff_start
  unfold CategoryTheory.Prod.sectR CategoryTheory.Prod.mkHom
  eff

lemma swap : GoalOf @CatAPI.swap := by
  eff_start
  unfold CategoryTheory.Prod.swap
  eff

lemma prod' : GoalOf @CatAPI.prod' := by
  eff_start
  unfold CategoryTheory.Functor.prod' CategoryTheory.Prod.mkHom
  eff

lemma prodF : GoalOf @CatAPI.prodF := by
  eff_start
  unfold CategoryTheory.Functor.prod CategoryTheory.Prod.mkHom
  eff

/-! ## Opposite category -/

lemma op : GoalOf @CatAPI.op := by
  eff_intro' J
  eff_split
  · let e : J ≃ Jᵒᵖ := ⟨Opposite.op, Opposite.unop, fun _ => rfl, fun _ => rfl⟩
    eff_apply can_finData_transfer J _ e
    · unfold e; eff
    · eff
  eff_split
  · eff_intro i j
    let e : (j.unop ⟶ i.unop) ≃ (i ⟶ j) := ⟨(·.op), (·.unop), fun _ => rfl, fun _ => rfl⟩
    eff_apply can_finData_transfer _ _ e
    · unfold e; eff
    · eff
  eff_split
  · eff_intro i
    eff_change getE (𝟙 i.unop)
    eff
  · eff_intro _ _ _ f g
    eff_change getE (g.unop ≫ f.unop)
    eff

/-! ## Full subcategories -/

lemma fullSub : GoalOf @CatAPI.fullSub := by
  eff_intro' J P
  eff_split
  · let e : {j // P j} ≃ P.FullSubcategory :=
      ⟨fun j => ⟨j.1, j.2⟩, fun x => ⟨x.obj, x.property⟩, fun _ => rfl, fun _ => rfl⟩
    eff_apply can_finData_transfer _ _ e
    · unfold e; eff
    · eff
  eff_split
  · eff_intro i j
    let e : (i.obj ⟶ j.obj) ≃ (i ⟶ j) :=
      ⟨P.homMk, (·.hom), fun _ => rfl, fun _ => rfl⟩
    eff_apply can_finData_transfer _ _ e
    · unfold e; eff
    · eff
  eff_split
  · eff_intro i; eff_change getE (𝟙 i.obj); eff
  · eff_intro _ _ _ f g; eff_change getE (f.hom ≫ g.hom); eff

/-! ## Functor categories -/

private abbrev Maps {J K : Type} [SmallCategory J] [SmallCategory K] (X : J → K) :=
  {f : ∀ i j, (i ⟶ j) → (X i ⟶ X j) //
    (∀ i, f i i (𝟙 i) = 𝟙 (X i)) ∧
    (∀ i j k (g : i ⟶ j) (h : j ⟶ k), f i k (g ≫ h) = f i j g ≫ f j k h)}

lemma functor : GoalOf @CatAPI.functor := by
  eff_intro' J K
  eff_split
  · let e : (Σ X : J → K, Maps X) ≃ (J ⥤ K) :=
      ⟨fun p => ⟨p.1, @p.2.1, p.2.2.1, @p.2.2.2⟩,
       fun F => ⟨F.obj, @F.map, F.map_id, @F.map_comp⟩,
       fun _ => rfl, fun _ => rfl⟩
    eff_apply can_finData_transfer _ _ e
    · eff_split <;> eff_intro (z, h) <;> eff_apply h
    · eff
  eff_split
  · eff_intro F G
    let e : App F G ≃ (F ⟶ G) :=
      ⟨fun a => NatTrans.mk a.1 a.2, fun η => ⟨η.app, @η.naturality⟩,
       fun _ => rfl, fun _ => rfl⟩
    eff_apply can_finData_transfer _ _ e
    · eff_split <;> eff_intro (z, h) <;> eff_apply h
    · eff
  eff

/-! ## Assembly -/

private lemma finset (h : FinsetPrereq) : GoalOf @CatAPI.finset := by
  unfold FinsetPrereq at h
  eff_intro' ι
  eff_apply preorder <;> eff

public lemma assemblyStep (h : FinsetPrereq) : CatAPI :=
  ⟨fin, finset h, unit, prod, op, fullSub, functor,
   fst, snd, sectL, sectR, swap, prod', prodF,
   isoEq, isoEnum, isIso, CatProof.inv, natEq, natEnum⟩

end CatProof

end OAI.NumberTheory.Transcendence.Effective
