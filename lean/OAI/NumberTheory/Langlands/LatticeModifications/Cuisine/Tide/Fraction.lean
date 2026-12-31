module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Strip
import OAI.NumberTheory.Langlands.LatticeModifications.Denominator
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Tape across a strip lifts as a fraction

Iterate the denominator lemma rowwise; no support constraints.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

variable [Serre.Available.{0}]

section
variable {I : Type} {U : UFrame I} {B : I → Bench} {H : I → Heart}
variable {e : ∀ i, (B i).Eye (H i)}

private theorem echo_seq (X Y Z : Echo.Spoke U e) (f g) :
    Echo.map X Z (fun i => f i ≫ₐ g i) = Echo.map X Y f ≫ₐ Echo.map Y Z g := by
  unfold Echo.map
  rw [← (Heart.plan U H).map_seq]
  simp only [Bench.Eye.map_seq]

private theorem echo_aid (X : Echo.Spoke U e) :
    Echo.map X X (fun _ => aid _) = aid _ := by
  unfold Echo.map
  simp only [Bench.Eye.map_aid]
  apply (Heart.plan U H).map_aid

private theorem many (he : ∀ i, (e i).Rich) (X : Echo.Spoke U e)
    {α : Type} (Y : α → Echo.Spoke U e) (f : ∀ k, Mor X.eval (Y k).eval) (s : Finset α) :
    ∃ p, (Echo.map X X p).IsIso ∧ ∀ k ∈ s, ∃ g,
      Echo.map X X p ≫ₐ f k = Echo.map X (Y k) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => aid _, ?_, by simp⟩
    rw [echo_aid]
    exact (IsoA.refl _).hom_isIso
  | @insert k s _ ih =>
    obtain ⟨p, pi, pf⟩ := ih
    obtain ⟨q,g, qi, qf⟩ := Echo.denominator X (Y k) he (Echo.map X X p ≫ₐ f k)
    refine ⟨fun i => q i ≫ₐ p i, ?_⟩
    rw [echo_seq X X X q p]
    refine ⟨qi.seq pi, ?_⟩
    intro l hl
    rw [Mor.seq_assoc]
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact ⟨_, qf⟩
    obtain ⟨v,hv⟩ := pf l hl
    rw [hv]
    exact ⟨_, (echo_seq _ _ _ _ _).symm⟩

end

section Row
variable {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)} {L : Lens e U e'}
variable {G : Type} [AddCommGroup G] {R : Graded B.N G}
variable {R' : ∀ i, Graded (B' i).N G}

theorem has_matSail (D : L.Grade R R') (he : ∀ i, (e' i).Rich)
    (p q : L.Pkt G) (f : Mat R B.A p.left q.left) :
    ∃ d g, D.MatSail p q f d g := by
  have row (j : p.idx) :
      ∃ d, L.Den (p.term j).cross d ∧ ∀ k : q.idx, ∃ g,
        D.EntSail (p.term j) (q.term k) (f.at j k) d g := by
    let a := L.clasp (p.term j).cross
    let b (k : q.idx) := L.clasp
      (L.tensor (q.term k).cross (D.v ((q.term k).g - (p.term j).g)))
    obtain ⟨d,hd,h⟩ := many he ⟨_,a.ok⟩ (fun k => ⟨_, (b k).ok⟩)
      (fun k => a.lift (b k) (e.map (f.at j k).arr)) Finset.univ
    refine ⟨d,hd,?_⟩
    intro k
    obtain ⟨g,hg⟩ := h k (Finset.mem_univ _)
    exact ⟨g, hd, hg⟩
  choose d h hs using row
  choose g hg using hs
  exact ⟨fun i j => d j i, fun i j k => g j k i, h, hg⟩

end Row

omit [Serre.Available] in
private theorem shank {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
    (R : Graded N G) {F : AF N C} (A : Active F)
    (p : Pkt N G) (d : ∀ j, Mor (F (p.term j).aux) (F (p.term j).aux)) :
    ∃ m : Mat R A p p, m.Shank d := by
  classical
  refine ⟨fun j k => if h : j = k then
    h ▸ Ent.ofEq R A (x := p.term j) (y := p.term j) rfl (d j)
    else 0, ?_⟩
  constructor
  · simp [Mat.at]
  · intro _ _ h
    simp [Mat.at,h]

open Projector
variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}


private theorem packMx (s : Strip u p p') (t : Strip u q q')
    (f : ∀ i hi j, Mat (y.M.R j) (y.M.bench j).A
      ((s.pkt i hi).right j) ((t.pkt i hi).right j)) :
    ∃ g : MX y.M p' q', ∀ i hi, ∀ᶠ j in (b.over i).f,
      f i hi j ≍ g.val j (y.v.mask j) := by
  classical
  let T (j : J) (p q) := Mat (y.M.R j) (y.M.bench j).A p q
  let g (j : J) : T j (p' j) (q' j) :=
    if h : u.atRow (b.base j) then
      if e : T j _ _ = T j (p' j) (q' j) then cast e (f _ h j) else 0
    else 0
  refine ⟨fun j _ => g j, ?_⟩
  intro i hi
  filter_upwards [b.back i, s.right i hi, t.right i hi] with j back ep eq
  change f i hi j ≍ g j
  subst i
  rw [show g j = _ from dite_eq_left hi, dite_eq_left (congrArg₂ (T j) ep eq)]
  exact (cast_heq ..).symm


theorem has_tolls (he : ∀ j, (y.rod j).eye.Rich)
    (s : Strip u p p') (t : Strip u q q') (f : MX x.M p q) :
    ∃ k g, s.Tolls t f k g := by
  let a i hi : Mat (x.M.R i) (x.M.bench i).A
      (s.pkt i hi).left (t.pkt i hi).left :=
    cast (congrArg₂ _ (s.left i hi).symm (t.left i hi).symm)
      (f.val i (x.v.mask i))
  choose d g hg using fun i hi => has_matSail (u.foot i hi).grade he _ _ (a i hi)
  choose m hm using fun i hi j => shank (y.M.R j) (y.M.bench j).A
    ((s.pkt i hi).right j) (d i hi j)
  obtain ⟨k,hk⟩ := packMx s s m
  obtain ⟨g',hg'⟩ := packMx s t g
  exact ⟨k,g', .of_forall fun i hi =>
    ⟨_,_,_,_,hg i hi,hm i hi,cast_heq _ _,hk i hi,hg' i hi⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
