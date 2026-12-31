module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic

/-!
# A cofinal protocol, or how few launches to check?

To compare a reader against an established tester. Switch on a
possibly different live-label domain and reader. Verify acyclicity
on some seeds (rank zero and one-dimensional convoy pulses at zero
**label**) and on pivots only. Pivots are internally admissible
launches that can escort finite sets of tags jointly into the domain
and arbitrarily high in the positive cone. They also preserve the domain.

Everything run at a given stamp.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Cube Supply

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

/-- Partial tester license, for operating at the stamp `t` on `h`-live. -/
structure Passage.Permission (a : Passage M D) (e : Edict M D ι)
    (h : Heading D ι) (t : Stamp M) : Prop where
  level (p q f) : Lit e.st h p → Lit e.st h q → p.tag = q.tag →
    e.guard.OK e.st.U f → a.pass false p q f
  go (x : Context M D) {k p q f} :
    x.stamp = t → x.OK e.st →
    x.Use e.st p.box.use → x.Use e.st q.box.use →
    e.loom.OK p → e.loom.OK q →
    h.Live (x.sheet * p).tag → h.Live (x.sheet * q).tag →
    e.program.Go k p q f →
      a.pass k (x.sheet*p) (x.sheet*q) (f.wl x.sheet.box)

/-- Admissible internal launch. -/
abbrev Launch.Local (l : Launch M D) (e : Edict M D ι) :=
  l.OK e e.roles e.region

def Launch.bump (l : Launch M D) (v : Vtx l.n) :=
  (l.obj v).tag

namespace Voyage
variable (e : Edict M D ι) (h : Heading D ι) (t : Stamp M)

def Step (g : Launch M D → Prop) (P Q : Set (Entry I D)) :=
  ∀ A, RoleSpare e.st.U A → ∀ Z, ThinZone e.st.U Z →
    ∃ l : Launch M D, l.Local e ∧ g l ∧
      apartFrom e.st A l.all ∧ e.st.Before l.all t.text ∧
      (∀ v w (k : v ≤ w), (l.board.map k).Uses e.st.U (fun i => (Z i)ᶜ)) ∧
      (∀ c ∈ P, ∀ v ≠ ⊥, c + l.bump v ∈ Q) ∧
      (∀ c : Entry I D, e.st.F.supports c.width → h.Live c → ∀ v, h.Live (c + l.bump v))

inductive Escorts (g : Launch M D → Prop) : Set (Entry I D) → Set (Entry I D) → Prop where
| done {P R} : P ⊆ R → Escorts g P R
| step {P Q R} : Step e h t g P Q → Escorts g Q R → Escorts g P R

def Climbs (g : Launch M D → Prop) :=
  ∀ P : Set (Entry I D), P.Finite → (∀ c ∈ P, e.st.F.supports c.width) →
    ∀ x, Escorts e h t g P {c | h.Live c ∧ e.head.cone.Pos (Lab.qr (e.head.lab c) - x)}

def Pivot (r : Reader M D) (l : Launch M D) :=
  ∀ x : Context M D, x.stamp = t → x.OK e.st → x.Use e.st l.all →
    (l.board.wl x.sheet).Live h → r.Exact (l.board.wl x.sheet)

end Voyage

/-- Voyage criterion for testing on pivots and seeds only. -/
structure Reader.Voyage (r : Reader M D) (e : Edict M D ι)
    (h : Heading D ι) (t : Stamp M) : Prop where
  fine : t.Normal e.st
  via : ∃ a : Passage M D, a.Permission e h t ∧ a.Reads r e.st h
  rank_zero (p) (x : Context M D) :
    e.loom.OK p → rank M e.st.U p.box = 0 →
    x.stamp = t → x.OK e.st → x.Use e.st p.box.use →
    h.Live (x.sheet * p).tag →
      aid (r.obj (x.sheet * p)) = 0
  pulse (c : Convoy M D 1) (x : Context M D) :
    e.loom.Candidate c → e.head.lab c.fee = 0 →
    x.stamp = t → x.OK e.st → (∀ v, x.Use e.st (c.board.obj v).box.use) →
    (c.board.wl x.sheet).Live h → r.Exact (c.board.wl x.sheet)
  climbs : Voyage.Climbs e h t (Voyage.Pivot e h t r)

/-- Context compatible with the whole tester. -/
structure Context.Global (x : Context M D) (e : Edict M D ι) : Prop
    extends x.OK e.st where
  use (p) : e.loom.OK p → x.Use e.st p.box.use

/-- Global exactness at launches. -/
def Reader.Cruise (r : Reader M D) (e : Edict M D ι)
    (h : Heading D ι) (t : Stamp M) :=
  ∀ l : Launch M D, l.Local e →
    ∀ x : Context M D, x.stamp = t → x.Global e →
      (l.board.wl x.sheet).Live h → r.Exact (l.board.wl x.sheet)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
