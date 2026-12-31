module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Ray
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Awning

/-!
# Every ray has a unique center on each valid model with scan.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {D : Setting R} {b : Bar R}
  {S : Shape R} {O : Layer S} {T : Trait S} {M : Model O T}
  {p : Scan D O.reed} {r : Ray S b} {d : D.Stone}

variable [ChartedAPI R.k]

lemma Here.uniq (v : M.Valid) {x y} (h : Here M p r d x) (k : Here M p r d y) :
    x = y := by
  have g := v.layer.hose b.full b.red b.loc
    (Prod.ext (h.time.trans k.time.symm) (h.data.trans k.data.symm))
    (h.pick.trans k.pick.symm)
  have u := awning (t := O.t) v.layer.charted v.proper v.iso b.full
    (M.map.app y) k.nz
  exact u.unique g rfl

lemma here (v : M.Valid) (p : Scan D O.reed) (r : Ray S b) (d : D.Stone) :
    ∃ x, Here M p r d x := by
  obtain ⟨a,e,f⟩ := v.layer.hose_fill b.full b.red b.loc
    (b.t, (S.forget le_top).app r.x) (p.pick r.i d).1
    (Prod.ext (b.zero.trans (p.pick _ _).2.symm) (by
      change (S.atlas _).map _ _ = O.spBase.app _
      rw [← (S.forget _).naturality,r.match_x]
      exact (p.base r.i d).symm))
  obtain ⟨x,rfl⟩ := (awning (t := O.t) v.layer.charted v.proper v.iso b.full a
    (by rw [show O.t.app a = b.t from congrArg Prod.fst e]; exact b.nz)).exists
  exact ⟨x,congrArg Prod.fst e,congrArg Prod.snd e,f⟩

variable {S' S'' : Shape R} {O' : Layer S'} {O'' : Layer S''}
  {T' : Trait S'} {T'' : Trait S''} {M' : Model O' T'} {M'' : Model O'' T''}
  {p' : Scan D O'.reed} {p'' : Scan D O''.reed}

lemma Traces.trans {rel rel' rel'' f g}
    (hf : Traces M M' p p' rel f) (hg : Traces M' M'' p' p'' rel' g)
    (v : M'.Valid)
    (h : ∀ ⦃b : Bar R⦄ ⦃r : Ray S b⦄ ⦃s : Ray S'' b⦄, rel'' r s →
      ∃ t, rel r t ∧ rel' t s) :
    Traces M M'' p p'' rel'' (f.comp g) := by
  intro _ _ _ d _ _ r x y e
  obtain ⟨t,h₁,h₂⟩ := h r
  obtain ⟨_,u⟩ := here v p' t d
  exact (hf h₁ x u _).trans (hg h₂ u y _)
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
