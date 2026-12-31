module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreInj
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dest
import OAI.NumberTheory.Langlands.AG.SmallSupport

/-!
# Rigidity of marked reductions

In ordinary special models over the chosen plaque, arrows on full marked
points are unique and lift over injective maps (of perfect algebras). Thus, e.g.,
declaring that a meromorphic curve test follows a specified reduction at a spectral
point by exhibiting that reduction **up to actor after extension**
pins down even residue-curve prolongations, provided they are compatible
with the plaque. This explains why this kind of compatibility certificate
specifies true reduction in a sweep curvature hypothesis even if the model
layer itself is non-separated. Full marking (badge) is important.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O}
  {D : Setting R} {r : Reading D O} {A B : R.Alg}
  [PerfectRing A R.p] [PerfectRing B R.p]

lemma RootPt.act_unique {x : RootPt X A} {a a' : S.Actor ⊤ A}
    {h h'} (e : x.act a h = x.act a' h') : a = a' :=
  x.badge.freely (congrArg RootPt.badge e)

lemma Badge.act_over {x y : Badge S A} {f : A ⟶ B}
    (inj : Function.Injective f) {a' h'}
    (e : (x.map f).act a' h' = y.map f) :
    ∃ a h, x.act a h = y ∧ Actor.map f a = a' := by
  have i : (x.map f).score.strings = (y.map f).score.strings := by rw [← e, strings_act]
  rw [score_map, score_map, Score.strings_map, Score.strings_map] at i
  obtain ⟨a,h,rfl⟩ := exists_act (RatStrings.map_injective inj i)
  rw [map_act] at e
  exact ⟨_,_,rfl, freely _ e.symm⟩

omit [PerfectRing B R.p] in
private lemma RootPt.eq_same {d : D.Stone} {x y : RootPt X A} {f : A ⟶ B}
    (sep : X.Valid) (inj : Function.Injective f)
    (ix : d ∈ x.event r) (iy : d ∈ y.event r)
    (eb : x.badge = y.badge) (ef : x.map f = y.map f) : x = y := by
  refine RootPt.ext eb (sep.proper.separated.injective inj ?_ (congrArg RootPt.pt ef))
  rw [← show _ = _ from ix, ← show _ = _ from iy, eb]

lemma RootPt.act_over {d : D.Stone} {x y : RootPt X A} {f : A ⟶ B}
    (sep : X.Valid) (inj : Function.Injective f)
    (ix : d ∈ x.event r) (iy : d ∈ y.event r)
    {a' h'} (e : (x.map f).act a' h' = y.map f) :
    ∃ a h, x.act a h = y ∧ Actor.map f a = a' := by
  have eb' : (x.badge.map f).act a' h' = y.badge.map f := congrArg RootPt.badge e
  obtain ⟨a,h,eb,rfl⟩ := Badge.act_over inj eb'
  refine ⟨a,h,eq_same sep inj ?_ iy eb ?_,rfl⟩
  · rwa [event_act]
  rwa [map_act]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
