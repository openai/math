module

public import OAI.NumberTheory.Langlands.RankEmb
import OAI.NumberTheory.Langlands.PP.Identification

/-!
# Comparing PP models via join-scenes

A surjective presentation preserving binary joins and forward images is
enough for recognition by the ranks of the presenting predicates.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP

variable {C : Ac}

/-- A surjective presentation preserving binary joins and forward images. -/
structure JoinScene (S T : RawPP C) where
  val : ∀ {X}, S.pred X → T.pred X
  surj {X} : Function.Surjective (val (X := X))
  sup {X} (p q : S.pred X) : val (p ⊔ q) = val p ⊔ val q
  map {X Y} (f : Mor X Y) (p : S.pred X) : val (S.map f p) = T.map f (val p)

end OAI.NumberTheory.Langlands.RawPP
end

namespace OAI.NumberTheory.Langlands.RawPP.JoinScene

variable {C : Ac} {G : Type} [AddCommGroup G] [PartialOrder G]
  {S : RawPP C} {T U : RankPP C G}
  (a : S.JoinScene T.toRawPP) (b : S.JoinScene U.toRawPP)

/-- If two models have scenes with identical lengths, there is an
isomorphism matching the scenes. -/
public theorem compare (h : ∀ {X} (p : S.pred X), U.len (b.val p) = T.len (a.val p)) :
    ∃ i : T.Emb U, (∀ {X}, Function.Surjective (i.app (X := X))) ∧
      ∀ {X} (p : S.pred X), i (a.val p) = b.val p := by
  have key {V : RankPP C G} {X} (x y : V.pred X) :
      x ≤ y ↔ V.len (x ⊔ y) = V.len y := by
    rw [← sup_eq_right]
    exact ⟨fun he => by rw [he], fun he => by
      by_contra hn
      exact (V.strict (lt_of_le_of_ne le_sup_right (Ne.symm hn))).ne he.symm⟩
  have ord {X} (p q : S.pred X) : b.val p ≤ b.val q ↔ a.val p ≤ a.val q := by
    rw [key, key, ← a.sup, ← b.sup, h, h]
  have eqn {X} (p q : S.pred X) : b.val p = b.val q ↔ a.val p = a.val q := by
    rw [le_antisymm_iff, le_antisymm_iff, ord, ord]
  let e (X) : T.pred X ≃o U.pred X :=
    { toFun := fun x => b.val (a.surj x).choose
      invFun := fun y => a.val (b.surj y).choose
      left_inv := fun x => ((eqn ..).mp (b.surj _).choose_spec).trans (a.surj x).choose_spec
      right_inv := fun y => ((eqn ..).mpr (a.surj _).choose_spec).trans (b.surj y).choose_spec
      map_rel_iff' := by
        intro x y
        change b.val _ ≤ b.val _ ↔ x ≤ y
        rw [ord, (a.surj x).choose_spec, (a.surj y).choose_spec] }
  have spec {X} (p : S.pred X) : e X (a.val p) = b.val p :=
    (eqn ..).mpr (a.surj _).choose_spec
  let i : T.toPP.Identification U.toPP :=
    ⟨e, by
      intro X Y f x y
      obtain ⟨p,rfl⟩ := a.surj x
      obtain ⟨q,rfl⟩ := a.surj y
      rw [spec, spec, ← b.map, ← a.map, ord]⟩
  have len {X} (x : T.pred X) : U.len (e X x) = T.len x := by
    obtain ⟨p,rfl⟩ := a.surj x
    rw [spec, h]
  exact ⟨⟨i.toHom, len⟩, fun {X} => (e X).surjective, spec⟩

end OAI.NumberTheory.Langlands.RawPP.JoinScene
