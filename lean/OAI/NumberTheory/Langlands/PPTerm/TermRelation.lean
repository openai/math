module

public import OAI.NumberTheory.Langlands.TermOccs
public import OAI.NumberTheory.Langlands.Cospan
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel
import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Terms as relations on their variable occurrences

Uniformly in all PP systems, evaluation of a term is the relational image of the
product of its variable occurrences. The relation can be presented by a cospan.
This will also give two other normal forms, map/pre and pre/map.
-/

namespace OAI.NumberTheory.Langlands.PPTerm

open scoped Ac
open bip

variable {C : Ac} {X Y A B : C}

section

private def push (r : Cospan (bip A X)) (f : Mor X Y) : Cospan (bip A Y) :=
  r.map (bip.map (aid A) f)

private def pull (r : Cospan (bip A Y)) (f : Mor X Y) : Cospan (bip A X) :=
  r.pre (bip.map (aid A) f)

private def parallel (r : Cospan (bip A X)) (s : Cospan (bip B Y)) :
    Cospan (bip (bip A B) (bip X Y)) :=
  (r.pre (bip.map fst fst)).inf (s.pre (bip.map snd snd))

variable (S : PP C)

private theorem push_ok (r : Cospan (bip A X)) (f : Mor X Y) (p : S.pred A) :
    S.image ((push r f).eval S) p = S.map f (S.image (r.eval S) p) := by
  rw [push, Cospan.eval_map]
  simp [pp_chase]
  intro x
  exact ⟨fun ⟨a,p,y,r,e⟩ => ⟨y,⟨a,p,r⟩,e⟩, fun ⟨y,⟨a,p,r⟩,e⟩ => ⟨a,p,y,r,e⟩⟩

private theorem pull_ok (r : Cospan (bip A Y)) (f : Mor X Y) (p : S.pred A) :
    S.image ((pull r f).eval S) p = S.pre f (S.image (r.eval S) p) := by
  rw [pull, Cospan.eval_pre]
  simp [pp_chase]

private theorem parallel_ok (r : Cospan (bip A X)) (s : Cospan (bip B Y))
    (p : S.pred A) (q : S.pred B) :
    S.image ((parallel r s).eval S) (S.prod p q) =
      S.prod (S.image (r.eval S) p) (S.image (s.eval S) q) := by
  rw [parallel, Cospan.eval_inf, Cospan.eval_pre, Cospan.eval_pre]
  simp [pp_chase]
  intro x y
  exact ⟨fun ⟨a,b,⟨p,q⟩,r,s⟩ => ⟨⟨a,p,r⟩,b,q,s⟩,
    fun ⟨⟨a,p,r⟩,b,q,s⟩ => ⟨a,b,⟨p,q⟩,r,s⟩⟩

end

/-- Express a term as the image, by a relation, of the product
of its variable occurrences. -/
public theorem exists_image {V : C → Type*} (t : PPTerm V X) :
    ∃ r : Cospan (bip t.occs.wire X), ∀ (S : PP C) (e : ∀ {X}, V X → S.pred X),
      t.eval e = S.image (r.eval S) (t.occs.eval e) := by
  induction t with
  | var x =>
    rw [occs]
    refine ⟨Cospan.range (lift (aid _) (aid _)), fun S e => ?_⟩
    rw [eval, Cospan.eval_range, PPOccs.eval]
    simp [pp_chase]
  | top =>
    rw [occs]
    refine ⟨Cospan.top _, fun S e => ?_⟩
    rw [eval, Cospan.eval_top, PPOccs.eval]
    simp [pp_chase]
  | bot =>
    rw [occs]
    refine ⟨Cospan.bot _, fun S e => ?_⟩
    rw [eval, Cospan.eval_bot, PPOccs.eval]
    simp [pp_chase]
  | map f t h =>
    rw [occs]
    obtain ⟨r,hr⟩ := h
    refine ⟨push r f, fun S e => ?_⟩
    rw [push_ok, eval, hr]
  | pre f t h =>
    rw [occs]
    obtain ⟨r,hr⟩ := h
    refine ⟨pull r f, fun S e => ?_⟩
    rw [pull_ok, eval, hr]
  | inf s t h k =>
    rw [occs]
    obtain ⟨r,hr⟩ := h
    obtain ⟨u,hu⟩ := k
    refine ⟨pull (parallel r u) (lift (aid _) (aid _)), fun S e => ?_⟩
    rw [PPOccs.eval, pull_ok, parallel_ok, S.pre_lift_prod, S.pre_aid, S.pre_aid, eval, hr, hu]
  | sup s t h k =>
    rw [occs]
    obtain ⟨r,hr⟩ := h
    obtain ⟨u,hu⟩ := k
    refine ⟨push (parallel r u) (desc (aid _) (aid _)), fun S e => ?_⟩
    rw [PPOccs.eval, push_ok, parallel_ok, S.map_desc_prod, S.map_aid, S.map_aid, eval, hr, hu]

end OAI.NumberTheory.Langlands.PPTerm
