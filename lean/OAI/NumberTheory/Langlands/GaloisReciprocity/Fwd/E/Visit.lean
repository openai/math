module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Pressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

/-!
# Visiting physical stages of a farm

Each scene stage (generic slot, lens or wet aperture) for the active
state gives a physical instrument by using the active hidden-wire port.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Station.State

variable {e : Station P} (y : e.State)

/-- Mount the instrument on this active state. -/
abbrev kit : Instrument P.setup P.ι where
  k := e.k
  D := P.D e.m
  S := e.g.S
  C := e.c
  A := y.A
  p := y.p

end Station.State

variable {f : Farm P U} {y : f.State}

structure Visit (y : f.State) where
  pane : I → Type
  [finite (i) : Fintype (pane i)]
  stage (i) : Stage (f i).g.S (pane i) (y i).A

namespace Visit
attribute [instance] finite

variable (u : Visit y)

abbrev date (i : I) : Date P.setup P.ι where
  toInstrument := (y i).kit
  pane := u.pane i
  T := u.stage i

abbrev cal : Calendar P.setup P.ι I := ⟨U.ultra, u.date⟩

def Good : Prop :=
  ∀ᶠ i in U.f, (u.stage i).Sound ∧ (u.stage i).rank = 1

/-- An address attestation on panes. -/
abbrev Addr := ∀ i, u.pane i → (f i).g.Addr

/-- Rows at attested addresses. -/
def row (b : Ori) (a : u.Addr) : u.cal.Row :=
  fun z => (f z.1).row b (a z.1 z.2)

end Visit

namespace Farm

variable (f : Farm P U)

/-- Visit a low-side mesh slot. -/
abbrev dry (y : f.State) (B : I → Box) : Visit y where
  pane i := (f i).g.Addr
  stage i := (f i).g.stage (y i).y ((f i).g.box .low (B i))

lemma dry_quote (y : f.State) (B : I → Box) (b : Ori) (i : I) (t : ℝ) :
    let v := f.dry y B
    v.cal.quote (E.level b) b (v.row b (fun _ a => a)) i t = f.mid y B b t i := by
  cases b <;> rfl

lemma Tuned.cap {f : Farm P U} {y : f.State} (h : f.Tuned y) {B}
    (hb : f.Medium B) (b : Ori) :
    let v := f.dry y B
    v.cal.Cap (E.level b) b (v.row b (fun _ a => a)) := by
  intros v t s ht hs ε he
  refine (h.probe hb b ht hs _ (lt_add_of_pos_right _ he)).mono ?_
  dsimp only [v]
  intros i h
  rw [f.dry_quote, f.dry_quote]
  exact h

end Farm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
