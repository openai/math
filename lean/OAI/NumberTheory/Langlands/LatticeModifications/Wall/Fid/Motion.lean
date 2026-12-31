module

public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.AG.ChowFlat

/-!
Parameter rigidity for a meadow translation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open AG Space CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatBasic k] {A X : Space k}

public lemma stationary (ha : BHomotopy (toPt A)) (hx : BRep (toPt X))
    (f : A ×ₛ X ⟶ A ×ₛ X) [IsIso f] (over : f ≫ prod.fst = prod.fst)
    (g : X ⟶ X) [IsIso g] (a b : pt k ⟶ A)
    (fa : prod.lift (toPt X ≫ a) (𝟙 X) ≫ f = prod.lift (toPt X ≫ a) (𝟙 X))
    (fb : prod.lift (toPt X ≫ b) (𝟙 X) ≫ f = g ≫ prod.lift (toPt X ≫ b) (𝟙 X))
    (θ : AbsOp X) :
    Op.chain θ (flatOp g) = θ := by
  have s := (prod.isPullback A X).flip
  have ff := (BSmooth.iso f).flat
  obtain ⟨θ', h⟩ := (ha.bijective hx s).2 ((θ.base s).thenAs (flatOp f) over)
  change θ'.base s = _ at h
  let i (x : pt k ⟶ A) := prod.lift (toPt X ≫ x) (𝟙 X)
  have aux (x : pt k ⟶ A) (p : X ⟶ X) [IsIso p] (e : i x ≫ f = p ≫ i x) :
      Op.chain θ (flatOp p) = θ' := by
    have e' : i x ≫ prod.snd = 𝟙 X := rfl
    have e'' : x ≫ toPt A = 𝟙 _ := Subsingleton.elim ..
    have s' : IsPullback (i x) (toPt X) prod.fst x := by
      refine IsPullback.of_right ?_ rfl s
      rw [e', e'']
      exact .id_horiz _
    have t : IsPullback (i x) p f (i x) := .of_vert_isIso ⟨e⟩

    have comp (α : AbsOp X) : ((α.base s).base s') = α := by
      rw [Op.base_base]
      simp only [e', e'', Op.base_id]
    have hh := comp θ'
    rw [h, Op.thenAs_base _ _ (hx.base s) ff.rep s' t (Subsingleton.elim ..),
      comp, flatOp_base ff] at hh
    exact hh
  rw [aux b g fb, ← aux a (𝟙 _) (fa.trans (Category.id_comp _).symm),
    flatOp_id, Op.chain]
  exact θ.thenAs_unit hx

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
