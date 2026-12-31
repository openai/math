module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Strip
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Every batch has a strip after changing it by an MX isomorphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Projector

def grades {N : Ac.{0}} (p : Pkt N Grade) : Set Grade :=
  Set.range fun j => (p.term j).g

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}


structure Shadow (u : P.Band) (p : Batch x.M.N) (p' : Batch y.M.N) where
  core : Batch x.M.N
  strip : Strip u core p'
  ev : ∀ᶠ i in x.U.f, grades (core i) = grades (p i)
  go : MX x.M p core
  back : MX x.M core p
  fst : (go.seq back).Same x.U (MX.id _ _)
  snd : (back.seq go).Same x.U (MX.id _ _)

omit [Serre.Available] in
theorem id_same (x : Lot K I) (p) :
    ((MX.id x.M p).seq (.id _ _)).Same x.U (.id _ _) :=
  .of_forall fun _ _ => Mat.id_seq _

def shadow (s : Strip u p p') : Shadow u p p' where
  core := p
  strip := s
  ev := .of_forall fun _ => rfl
  go := .id _ _
  back := .id _ _
  fst := id_same _ _
  snd := id_same _ _

theorem Shadow.same (s : Shadow u p p') :
    ∀ᶠ j in y.U.f, grades (p' j) = grades (p (b.base j)) := by
  apply (b.assemble (P := fun i j => grades (p' j) = grades (p i))).2
  filter_upwards [s.ev, u.large] with i he hu
  filter_upwards [s.strip.right i hu] with j hj
  rw [← hj, ← he, ← s.strip.left i hu]
  rfl

/-- Lift packet family of global atoms. -/
def dressPkt (x : Lot K I) (i : I) (w : Pkt K Grade) : Pkt (x.M.N i) Grade :=
  ⟨w.idx, fun j => (x.rod i).atom (w.term j)⟩

def dress (x : Lot K I) (w : I → Pkt K Grade) : Batch x.M.N :=
  fun i => dressPkt x i (w i)

def printStrip (u : P.Band) (w : I → Pkt K Grade) :
    Strip u (dress x w) (dress y (w ∘ b.base)) where
  pkt i hi := ⟨(w i).idx, fun j => (u.foot i hi).atom ((w i).term j)⟩
  left _ _ := rfl
  right i hi := (b.back i).mono fun _ hj => by subst i; rfl

def Covers (x : Lot K I) (i : I) : Prop :=
  ∀ v, ∃ a, (x.M.bench i).rank (x.wires i a) = (x.M.bench i).rank v

def Spans (x : Lot K I) : Prop := ∀ᶠ i in x.U.f, Covers x i

set_option backward.isDefEq.respectTransparency.types false in
omit [Serre.Available] in
private theorem redress (x : Lot K I) (i : I) (p : Pkt (x.M.N i) Grade) :
    ∃ w : Pkt K Grade,
    ∃ f : Mat (x.M.R i) (x.M.bench i).A p (dressPkt x i w),
    ∃ g : Mat (x.M.R i) (x.M.bench i).A (dressPkt x i w) p,
      Covers x i → grades (dressPkt x i w) = grades p ∧
        f.seq g = Mat.id _ _ _ ∧ g.seq f = Mat.id _ _ _ := by
  by_cases h : Covers x i
  swap
  · exact ⟨.zero _ _,0,0,fun hh => (h hh).elim⟩
  choose a ha using fun j => h (p.term j).aux
  let e j := Classical.choice ((x.M.bench i).iso (ha j).symm)
  let w : Pkt K Grade := ⟨p.idx, fun j => ⟨(p.term j).g, a j⟩⟩
  refine ⟨w,Mat.rows (fun j => j) (fun j => Ent.ofEq _ _ rfl (e j).hom),
    Mat.rows (fun j => j) (fun j => Ent.ofEq _ _ rfl (e j).inv), fun _ => ⟨rfl,?_,?_⟩⟩
  · rw [Mat.rows_seq_rows, Mat.id]
    apply congrArg
    funext j
    rw [Ent.ofEq_seq, IsoA.hom_inv]
    rfl
  · rw [Mat.rows_seq_rows, Mat.id]
    apply congrArg
    funext j
    rw [Ent.ofEq_seq, IsoA.inv_hom]
    rfl

theorem exists_shadow (u : P.Band) (covers : Spans x) (p : Batch x.M.N) :
    ∃ p', Nonempty (Shadow u p p') := by
  choose w f g h using fun i => redress x i (p i)
  exact ⟨_, ⟨{
    core := dress x w
    strip := printStrip u w
    ev := covers.mono fun i hi => (h i hi).1
    go := fun i _ => f i
    back := fun i _ => g i
    fst := covers.mono fun i hi _ => (h i hi).2.1
    snd := covers.mono fun i hi _ => (h i hi).2.2 }⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
