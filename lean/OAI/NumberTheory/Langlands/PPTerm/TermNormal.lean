module

public import OAI.NumberTheory.Langlands.TermOccs
import OAI.NumberTheory.Langlands.PPTerm.TermRelation
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel

/-!
# Normal forms for PP terms

Every term is uniformly expressible as

* image of preimage of (product of occurrences times 0);
* preimage of image of (product of occurrences times ⊤).

Both retain the variable occurrences exactly. For the variable-free case,
see also TermCospan.
-/

public section

namespace OAI.NumberTheory.Langlands.PPTerm

open scoped Ac
open bip

variable {C : Ac} {X : C} {V : C → Type*}

theorem exists_map_pre (t : PPTerm V X) :
    ∃ (Y Z : C) (f : Mor Y X) (g : Mor Y (bip t.occs.wire Z)),
      ∀ (S : PP C) (e : ∀ {X}, V X → S.pred X),
        t.eval e = S.map f (S.pre g (S.prod (t.occs.eval e) ⊥)) := by
  obtain ⟨r,hr⟩ := t.exists_image
  refine ⟨_, _, fst ≫ₐ snd, lift (fst ≫ₐ fst) r.matrix, fun S e => ?_⟩
  rw [hr]
  simp [pp_chase, RawPP.Model.mem_eval_iff]

theorem exists_pre_map (t : PPTerm V X) :
    ∃ (Y Z : C) (f : Mor X Y) (g : Mor (bip t.occs.wire Z) Y),
      ∀ (S : PP C) (e : ∀ {X}, V X → S.pred X),
        t.eval e = S.pre f (S.map g (S.prod (t.occs.eval e) ⊤)) := by
  obtain ⟨r,hr⟩ := t.exists_image
  refine ⟨_, _, inr ≫ₐ r.f, desc (-(inl ≫ₐ r.f)) r.g, fun S e => ?_⟩
  rw [hr]
  simp [pp_chase, RawPP.Model.mem_eval]
  intro x
  exact exists_congr fun y => and_congr Iff.rfl (exists_congr fun z => by
    rw [neg_add_eq_iff_eq_add, ← map_add, S.model.pair_add_pair, add_zero, zero_add])

end OAI.NumberTheory.Langlands.PPTerm
