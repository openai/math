module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head

/-!
# Palette and price drawer at a head
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Mandate Wall

lemma basis {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    {d : Dial S σ} {u} (h : d.Lifts u) : ∃ M, d.Basis M := by
  obtain ⟨M, hM⟩ := (Set.finite_range (fun z : S.Panel × σ => |u z.1 z.2|)).bddAbove
  refine ⟨M, fun j => ⟨u j, ?_, fun i => hM (Set.mem_range_self (j, i))⟩⟩
  rw [h j]
  funext i
  simp [Regalia.kronecker, Pi.single_apply]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}

abbrev shape (H : Head P) := P.s.q.form H.neutral

abbrev dial (H : Head P) (d : Bool) : Dial (shape H) (P.side d) :=
  P.s.q.dial H.neutral _ (P.t.sched.paint _)

lemma brackets (g : P.Good) (d : Bool) :
    P.s.q.Brackets (P.side d) (P.t.sched.paint _) := by
  have sub : P.side d ⊆ P.F := by cases d; exact P.left; exact P.right
  exact P.s.q.brackets_paint _ _ (fun _ h => ⟨g.strict (sub h) _, g.spread (sub h)⟩)

lemma drawer_valid {H : Head P} (g : P.Good) {d : Bool} {u}
    (h : (dial H d).Lifts u) : (dial H d).Valid := by
  have ne : (P.side d).Nonempty := by
    cases d
    · exact ⟨_, P.i.property⟩
    · exact ⟨_, P.j.property⟩
  obtain ⟨_, b⟩ := basis h
  exact P.s.q.dial_valid _ g.sane.ordinary ne (brackets g d) b

open AG AG.Space

abbrev Credits (l : S.Scope p) : Type _ :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.weights

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]

abbrev price (H : Head P) (d : Bool) (f : Creator (shape H)) :
    Redemption H.D.A (dial H d) :=
  f.price _ _

/-- Paid claim on an invoice. -/
abbrev Owed (H : Head P) (d : Bool) (f : Creator (shape H))
    {X : H.D.Rig} (w : Credits l)
    (p : Peak.Invoice (H.counter d X).dir) : Prop :=
  Paid (price H d f) w p

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
