module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.LensGrade

/-!
# Matching concrete mixers along a Lens
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade

open Filter PIT Stamping Supply
open scoped Ac
variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {X Y : B.N} {X' Y' : ∀ i, (B' i).N}
variable {L : Lens e U e'}
variable {r : Graded B.N PIT.Grade} {r' : ∀ i, Graded (B' i).N PIT.Grade}
variable (g : L.Grade r r') {α : Type}

def Turn (c : L.Cross X X') {A : Tokens} (f : Mor X (r.v (deg A) ⊗ₒ X))
    (f' : ∀ i, Mor (X' i) ((r' i).v (deg A) ⊗ₒ X' i)) :=
  L.Pas c (L.tensor (g.v (deg A)) c) f f'

def MoverRel {A} (v : r.Mover A) (v' : ∀ i, (r' i).Mover A) :=
  ∃ c, g.Turn c v.val (fun i => (v' i).val)

def MixerRel {A : α → Tokens} (x : Turns r A) (x' : ∀ i, Turns (r' i) A) :=
  ∃ c, ∀ j, g.Turn c (x.send j) (fun i => (x' i).send j)

theorem stampedUnit :
    L.Pas L.unit (g.v (deg ∅)) r.book.unit (fun i => (r' i).book.unit) := by
  have aux (d) (h : (0:PIT.Grade) = d) :
      L.Pas L.unit (g.v d) (castArrow rfl (congrArg r.v h) r.unit.hom)
        (fun i => castArrow rfl (congrArg _ h) (r' i).unit.hom) := by
    cases h; exact g.unit
  exact aux _ deg_empty.symm

theorem stampedMul (A D E : Tokens) :
    L.Pas (L.tensor (g.v (deg A)) (g.v (deg D))) (g.v (deg E))
      (r.book.mul A D E) (fun i => (r' i).book.mul A D E) := by
  by_cases h : deg A + deg D = deg E
  · simp only [Graded.book, dite_eq_left h]
    exact g.mul h
  · simp only [Graded.book, dite_eq_right h]
    exact L.pas_zero ..

theorem stillTurn (c : L.Cross X X') :
    g.Turn c (still r X) (fun i => still (r' i) (X' i)) :=
  (L.lunit_inv c).seq (g.stampedUnit.wr c)

variable {g}

theorem Turn.wrap {A D} {v w v' w'} {c : L.Cross X X'} {d : L.Cross Y Y'}
    (p : g.Turn c (A := A) v v') (q : g.Turn d (A := D) w w') (E : Tokens) :
    g.Turn (L.tensor c d) (wrap v w E) (fun i => wrap (v' i) (w' i) E) := by
  unfold Turn at *
  let a := g.v (deg A)
  let b := g.v (deg D)
  have slide := (L.assoc_inv c b d).seq (((L.braid c b).wr d).seq (L.assoc b c d))
  exact (p.tensor q).seq <| (L.assoc a c _).seq <| (slide.wl a).seq <|
    (L.assoc_inv a b _).seq <| (g.stampedMul A D E).wr _

theorem Turn.arrow {A} {v : r.Mover A} {v' : ∀ i, (r' i).Mover A} {c}
    (h : g.Turn c v.val (fun i => (v' i).val)) (b : Bool) :
    g.Turn c (arrow v b) (fun i => arrow (v' i) b) := by
  cases b
  · exact g.stillTurn c
  · exact h

theorem matchPressed {p : Stamping.Ticket r α} {p' : ∀ i, Stamping.Ticket (r' i) α}
    (lifts : ∀ s A v, p s A v →
      ∃ v', g.MoverRel v v' ∧ ∀ᶠ i in U.f, p' i s A (v' i))
    {m D} {x : Turns r D} (h : Pressed p m x) :
    ∃ x', g.MixerRel x x' ∧ ∀ᶠ i in U.f, Pressed (p' i) m (x' i) := by
  induction h with
  | idle =>
    exact ⟨fun i => idle (r' i), ⟨L.unit, fun _ => g.stillTurn _⟩, .of_forall fun _ => .idle⟩
  | @jewel A v s c sp =>
    obtain ⟨v',⟨d,t⟩,ok⟩ := lifts _ _ _ sp
    exact ⟨fun i => jewel (v' i) s, ⟨d, fun _ => t.arrow _⟩, ok.mono fun _ => .jewel c⟩
  | @add _ _ _ _ _ s D _ c sp cat ih =>
    obtain ⟨v',⟨d,t⟩,ok⟩ := lifts _ _ _ sp
    obtain ⟨x',⟨b,h⟩,ok₀⟩ := ih
    exact ⟨fun i => add (x' i) (v' i) s D, ⟨L.tensor b d,
      fun j => (h j).wrap (t.arrow _) _⟩,
      (ok₀.and ok).mono fun _ w => .add w.1 c w.2 cat⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade
