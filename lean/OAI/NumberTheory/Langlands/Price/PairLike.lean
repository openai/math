module

public import OAI.NumberTheory.Langlands.Price.RelationDef
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Transfer of pairing tests across isomorphisms of bimodules

Only cross Homs matter to `PairBound` and `PairNull`.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Preadditive Limits

variable {C D : TriCat.{0}}
    {A : Type*} [Category* A] [Preadditive A]
    {B : Type*} [Category* B] [Preadditive B]
    {T : Type*} [Category* T] [Preadditive T]

structure PairLike (F : C ⥤ A) (G : D ⥤ A) (K : C ⥤ B) (L : D ⥤ B) : Prop where
  bound (P : Price C) (Q : Price D) (d : ℝ) : P.PairBound Q F G d ↔ P.PairBound Q K L d
  null (P : Price C) (Q : Price D) : P.PairNull Q F G ↔ P.PairNull Q K L

namespace PairLike

variable {F : C ⥤ A} {G : D ⥤ A} {K : C ⥤ B} {L : D ⥤ B}

lemma symm (h : PairLike F G K L) : PairLike K L F G :=
  ⟨fun _ _ _ => (h.bound ..).symm, fun _ _ => (h.null ..).symm⟩

lemma trans {M : C ⥤ T} {N : D ⥤ T} (h : PairLike F G K L) (g : PairLike K L M N) :
    PairLike F G M N :=
  ⟨fun _ _ _ => (h.bound ..).trans (g.bound ..), fun _ _ => (h.null ..).trans (g.null ..)⟩


open Function

private lemma transfer {U : ℕ → Type*} {V : ℕ → Type*}
    (e : ∀ i, U i → V i) (bij : ∀ i, Bijective (e i))
    (u : (∀ i, U i) → (∀ i, U i)) (v : (∀ i, V i) → (∀ i, V i))
    (h : ∀ x i, e i (u x i) = v (fun j => e j (x j)) i) :
    Bijective u ↔ Bijective v := by
  have b : Bijective (fun (x : ∀ i, U i) i => e i (x i)) :=
    (Equiv.piCongrRight fun i => Equiv.ofBijective _ (bij i)).bijective
  rw [← b.of_comp_iff' u, ← b.of_comp_iff v]
  exact iff_of_eq (congrArg _ (funext fun x => funext (h x)))

lemma of_map
    (s : ∀ X Y, (F.obj X ⟶ G.obj Y) →+ (K.obj X ⟶ L.obj Y))
    (bij : ∀ X Y, Bijective (s X Y))
    (left : ∀ {X X' Y} (f : X ⟶ X') (u : F.obj X' ⟶ G.obj Y),
      s X Y (F.map f ≫ u) = K.map f ≫ s X' Y u)
    (right : ∀ {X Y Y'} (u : F.obj X ⟶ G.obj Y) (g : Y ⟶ Y'),
      s X Y' (u ≫ G.map g) = s X Y u ≫ L.map g) :
    PairLike F G K L where
  bound P Q d := by
    constructor
    · intro h p X Y x y f
      obtain ⟨f,rfl⟩ := (bij X Y).surjective f
      rw [h x y f, map_zero]
    · intro h p X Y x y f
      exact (bij X Y).injective (by rw [map_zero]; exact h x y _)
  null P Q := by
    constructor
    · intro h
      constructor
      · intro X f Y b t
        exact (transfer _ (fun i => bij (X i) Y) _ _ (by intros; rw [map_sub,left])).mp (h.left f Y b t)
      · intro Y g X b t
        exact (transfer _ (fun i => bij X (Y i)) _ _ (by intros; rw [map_sub,right])).mp (h.right g X b t)
    · intro h
      constructor
      · intro X f Y b t
        exact (transfer _ (fun i => bij (X i) Y) _ _ (by intros; rw [map_sub,left])).mpr (h.left f Y b t)
      · intro Y g X b t
        exact (transfer _ (fun i => bij X (Y i)) _ _ (by intros; rw [map_sub,right])).mpr (h.right g X b t)

lemma post (F : C ⥤ A) (G : D ⥤ A) (H : A ⥤ B) [H.Additive]
    (bij : ∀ X Y, Bijective (@H.map (F.obj X) (G.obj Y))) :
    PairLike F G (F ⋙ H) (G ⋙ H) :=
  of_map (fun _ _ => H.mapAddHom) bij (fun _ _ => H.map_comp ..) (fun _ _ => H.map_comp ..)

lemma iso {K : C ⥤ A} {L : D ⥤ A} (i : F ≅ K) (j : G ≅ L) :
    PairLike F G K L := by
  let s (X Y) : (F.obj X ⟶ G.obj Y) →+ (K.obj X ⟶ L.obj Y) :=
    { toFun := fun f => i.inv.app X ≫ f ≫ j.hom.app Y
      map_zero' := by simp
      map_add' := fun _ _ => by rw [add_comp,comp_add] }
  apply of_map s
  · intro X Y
    refine ⟨fun _ _ h => (cancel_mono _).mp ((cancel_epi _).mp h), fun f => ?_⟩
    exact ⟨i.hom.app X ≫ f ≫ j.inv.app Y, by simp [s]⟩
  · intro X X' Y f u
    simp [s]
  · intro X Y Y' u g
    simp [s]

end PairLike
end OAI.NumberTheory.Langlands.Price
