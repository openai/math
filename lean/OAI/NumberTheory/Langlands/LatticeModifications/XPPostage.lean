module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Strip

/-!
# Sending a sparse matrix across a strip

A denominator can be chosen separately in each row, so we only
need the one-arrow `Issues` for the row's target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

section
variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
  {R : Graded N G} {F : AF N C} {A : Active F} {p q : Pkt N G}

def Mat.Routed (f : Mat R A p q) :=
  ∀ k, ∃ j : q.idx, ∀ l, l ≠ j → f.at k l = 0

lemma Mat.exists_shank
    (d : ∀ j, Mor (F (p.term j).aux) (F (p.term j).aux)) :
    ∃ f : Mat R A p p, f.Shank d := by
  classical
  let f : Mat R A p p := fun j k =>
    if h : k = j then h ▸ Ent.ofEq _ _ rfl (d k) else 0
  refine ⟨f,fun j => ?_,fun j k h => ?_⟩
  · exact dite_eq_left rfl
  · exact dite_eq_right (Ne.symm h)

end

namespace Lens.Grade
variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {L : Lens e U e'} {G : Type} [AddCommGroup G]
variable {R : Graded B.N G} {R' : ∀ i, Graded (B' i).N G}
variable (C : L.Grade R R')

lemma issue_routed (p q : L.Pkt G)
    {r : B.S.Region} {r' : ∀ i, (B' i).S.Region}
    (post : L.Issues r r')
    {f : Mat R B.A p.left q.left} (hr : f.Routed)
    (supp : ∀ k j, B.s.Supports r (f.at k j).arr) :
    ∃ d g, C.MatSail p q f d g := by
  classical
  choose addr hit using hr
  have one (k) :
      ∃ d g, C.EntSail (p.term k) (q.term (addr k)) (f.at k (addr k)) d g := by
    obtain ⟨d,g,h,-⟩ := post (p.term k).cross
      (L.tensor (q.term (addr k)).cross (C.v _)) _ (supp k (addr k))
    exact ⟨d,g,h⟩
  choose d g h using one
  have den (k) := Sail.den (h k)
  have two (k j) :
      ∃ g', C.EntSail (p.term k) (q.term j) (f.at k j) (d k) g' := by
    by_cases a : j = addr k
    · subst j; exact ⟨_,h k⟩
    · rw [hit k j a]
      exact ⟨fun _ => 0, (den k).zero _⟩
  choose g' h' using two
  exact ⟨fun i k => d k i, fun i k j => g' k j i, den, h'⟩

end Lens.Grade

namespace Emission.Projector
open PIT Filter

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band} {p q : Batch x.M.N} {p' q' : Batch y.M.N}

private lemma Strip.imports
    (s : Strip u p p') (t : Strip u q q') (i) (h : u.atRow i)
    (f : ∀ j, Mat (y.M.R j) (y.M.bench j).A ((s.pkt i h).right j) ((t.pkt i h).right j)) :
    ∃ k : MX y.M p' q', ∀ᶠ j in (b.over i).f, f j ≍ k.val j (y.v.mask j) := by
  classical
  let k : MX y.M p' q' := fun j _ =>
    if e : (s.pkt i h).right j = p' j ∧ (t.pkt i h).right j = q' j then
      cast (congrArg₂ (Mat _ _) e.1 e.2) (f j)
    else 0
  refine ⟨k,?_⟩
  filter_upwards [s.right i h,t.right i h] with j es et
  simp only [k,MX.val,dite_eq_left (And.intro es et)]
  exact (cast_heq _ _).symm

lemma Strip.tolls_routed (s : Strip u p p') (t : Strip u q q') (f : MX x.M p q)
    {r : Region x.M} {r' : Region y.M}
    (post : ∀ᶠ i in x.U.f, ∀ h, (P.scope.foot i h).lens.Issues (r i) r')
    (route : ∀ᶠ i in x.U.f, (f.val i (x.v.mask i)).Routed)
    (uses : f.Uses x.U r) :
    ∃ k g, s.Tolls t f k g := by
  have rows : ∀ᶠ i in x.U.f, ∃ z : MX y.M p' p' × MX y.M p' q', ∀ h : u.atRow i,
      ∃ a c d, ∃ (m : ∀ j, Mat (y.M.R j) (y.M.bench j).A
        ((s.pkt i h).right j) ((s.pkt i h).right j)),
        (u.foot i h).grade.MatSail (s.pkt i h) (t.pkt i h) a d c ∧
        (∀ j, (m j).Shank (d j)) ∧
        a ≍ f.val i (x.v.mask i) ∧
        (∀ᶠ j in (b.over i).f, m j ≍ z.1.val j (y.v.mask j)) ∧
        (∀ᶠ j in (b.over i).f, c j ≍ z.2.val j (y.v.mask j)) := by
    filter_upwards [post,route,uses,u.large] with i pos rout supp h
    have : ∃ a : Mat (x.M.R i) (x.M.bench i).A (s.pkt i h).left (t.pkt i h).left,
        a ≍ f.val i (x.v.mask i) ∧ a.Routed ∧
        ∀ k j, (x.M.bench i).s.Supports (r i) (a.at k j).arr := by
      rw [s.left,t.left]
      exact ⟨_,HEq.rfl,rout,supp _⟩
    obtain ⟨a,e,h₁,h₂⟩ := this
    obtain ⟨d,c,hc⟩ :=
      (u.foot i h).grade.issue_routed (s.pkt i h) (t.pkt i h) (pos _) h₁ h₂
    choose m hm using fun j =>
      Mat.exists_shank (p := (s.pkt i h).right j) (R := y.M.R j)
        (A := (y.M.bench j).A) (d j)
    obtain ⟨k,hk⟩ := s.imports s i h m
    obtain ⟨g,hg⟩ := s.imports t i h c
    exact ⟨(k,g),fun _ => ⟨a,c,d,m,hc,hm,e,hk,hg⟩⟩
  obtain ⟨z,hz⟩ := rows.choice
  refine ⟨(fun j => (z (b.base j)).1.val j),(fun j => (z (b.base j)).2.val j),?_⟩
  filter_upwards [hz] with i hi h
  obtain ⟨a,c,d,m,hc,hm,e,hk,hg⟩ := hi h
  refine ⟨a,c,d,m,hc,hm,e,?_,?_⟩
  · filter_upwards [hk,b.back i] with j hj ej
    subst i
    exact hj
  · filter_upwards [hg,b.back i] with j hj ej
    subst i
    exact hj

end Emission.Projector

end OAI.NumberTheory.Langlands.LatticeModifications
