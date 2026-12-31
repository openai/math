module

public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree

/-!
A general bivariant construction underlying the intrinsic edition
calibration. Suppose an action of parameter L on X, identity at 0,
by a family of automorphisms. We want to view an orbit map L → X
as a bivariant class carrying c ↦ [L]. For this it suffices that
we can carry c ↦ 1 on the point x being translated through L.

Indeed, operate by the L orientation (X × L is product over the
target via the action), then cut to {x} × L (using product over
the source). To check the result indeed works, compare the
restriction of the result to L=0.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open CategoryTheory AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Good (pt k)]
  {L X : Space k} [Good L] [Good X] [Good (prod X L)]

public lemma edict_act
    {θ : Op (toPt L)} {d} (strong : θ.Strong d) (surj : Function.Surjective θ.eval)
    (o : pt k ⟶ L)
    {a : prod X L ⟶ X} (ha : IsPullback prod.snd a (toPt L) (toPt X))
    (zero : prod.lift (𝟙 X) (toPt X ≫ o) ≫ a = 𝟙 X)
    {x : pt k ⟶ X} {c : CH X} (ξ : Op x) (ξc : ξ.eval c = ptClass _) :
    ∃ α : Op (prod.lift (toPt L ≫ x) (𝟙 L) ≫ a), α.eval c = θ.eval (ptClass _) := by
  let j := prod.lift (𝟙 X) (toPt X ≫ o)
  let i := prod.lift (toPt L ≫ x) (𝟙 L)
  have t : IsPullback (toPt L) i x prod.fst := by
    refine .of_bot ?_ (by simp [i]) ((prod.isPullback ..))
    rw [show x ≫ toPt X = 𝟙 _ from Subsingleton.elim ..,
      show i ≫ prod.snd = 𝟙 _ by simp [i]]
    exact .id_vert _
  have s : IsPullback (toPt X) j o prod.snd := by
    refine .of_bot ?_ (by simp [j]) ((prod.isPullback ..).flip)
    rw [show o ≫ toPt L = 𝟙 _ from Subsingleton.elim ..,
      show j ≫ prod.fst = 𝟙 _ by simp [j]]
    exact .id_vert _
  have r : IsPullback x o j i := by
    refine .of_right ?_ ?_ s
    · rw [show i ≫ prod.snd = 𝟙 _ by simp [i],
        show x ≫ toPt X = 𝟙 _ from Subsingleton.elim ..]
      exact .id_horiz _
    · apply (prod.isPullback ..).hom_ext
      · simp [i,j]; rw [← Category.assoc, show o ≫ toPt L = 𝟙 _ from Subsingleton.elim .., Category.id_comp]
      · simp [i,j]; rw [← Category.assoc, show x ≫ toPt X = 𝟙 _ from Subsingleton.elim .., Category.id_comp]
  obtain ⟨δ, _,hδ⟩ := strong.section_split (.id_horiz _) (k:=o) (Subsingleton.elim ..)
  rw [θ.base_id] at hδ
  have eval (y) : δ.eval (θ.eval y) = y := by
    rw [← θ.thenAs_eval δ (show o ≫ toPt L = 𝟙 _ from Subsingleton.elim ..) (.of_good _),
      hδ,Op.unit_eval]
  have cut : (δ.base s).eval (θ.act ha c) = c := by
    have hh := Op.thenAs_act θ δ (e := show o ≫ toPt L = 𝟙 _ from Subsingleton.elim ..)
      (.of_good _) (.of_good _) ha s zero (.id_vert _) c
    rw [Op.base_eval,← hh,hδ,Op.unit_act]
  refine ⟨(θ.base ha).thenAs (ξ.base t) rfl, ?_⟩
  rw [Op.thenAs_eval _ _ _ (.of_good _), Op.base_eval θ]
  obtain ⟨v,hv⟩ := surj ((ξ.base t).eval (θ.act ha c))
  rw [← hv]
  congr 1
  have h := Op.exchange (δ.base s) (ξ.base t) r (θ.act ha c)
  rw [cut,← hv,δ.base_act,ξ.base_act] at h
  have ie : i ≫ prod.snd = 𝟙 _ := by simp [i]
  have je : j ≫ prod.fst = 𝟙 _ := by simp [j]
  have xe : x ≫ toPt X = 𝟙 _ := Subsingleton.elim ..
  have oe : o ≫ toPt L = 𝟙 _ := Subsingleton.elim ..
  simp only [ie,je,xe,oe] at h
  exact (eval v).symm.trans (h.trans ξc)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
