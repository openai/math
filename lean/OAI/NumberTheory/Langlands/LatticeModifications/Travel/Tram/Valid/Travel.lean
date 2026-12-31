module

public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel

/-!
# Inducting commutative squares from tiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel.Tram.Valid

open CategoryTheory Supply

variable {I : Type} {U : UFrame I}
variable {P N C : Type*} [Canvas P] [Preorder P] [Category* C]
variable {R : Realm U P N} {T T' : Tram N C}
variable {x y : Stop U P N}

theorem tiled (v : T.Valid R) (v' : T'.Valid R)
    (u : ∀ x, T.atStop x ⟶ T'.atStop x)
    (sq : ∀ {x y n}, R.Tile x y n → CommSq (T.travel R x y) (u x) (u y) (T'.travel R x y))
    (hx : R.Apt x) (hy : R.Apt y) (le : x.tempo ≤ y.tempo) :
    CommSq (T.travel R x y) (u x) (u y) (T'.travel R x y) := by
  have aux {x y f} (h : T.Road R x y f) :
      R.Apt x ∧ R.Apt y ∧ x.tempo ≤ y.tempo ∧
        CommSq (T.travel R x y) (u x) (u y) (T'.travel R x y) := by
    induction h with
    | refl hx =>
      refine ⟨hx, hx, le_rfl, ?_⟩
      rw [v.travel_id hx, v'.travel_id hx]
      exact ⟨by simp⟩
    | edge t => exact ⟨t.src, t.tgt, t.step.1, sq t⟩
    | symm e _ ih =>
      obtain ⟨a,b,_,i⟩ := ih
      exact ⟨b,a,e.ge,v.travel_sq_rev v' a b e a b e i⟩
    | trans _ _ ih jh =>
      obtain ⟨a,b,s,i⟩ := ih
      obtain ⟨_,c,t,j⟩ := jh
      exact ⟨a,c,s.trans t,v.travel_sq_comp v' a b c s t a b c s t i j⟩
  exact (aux (v.road hx hy le)).2.2.2

end OAI.NumberTheory.Langlands.LatticeModifications.Travel.Tram.Valid
