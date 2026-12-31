module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Casting
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber

/-!
# Wide-trial interface

Solving a challenge with tests at bare displacements. The port/destination
sheets don't need to be homogeneous (nor even admissible); only reading
solutions and bounded lengths at the trial contexts are required.

Used for extending the tester’s packet and arrow vocabulary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Littoral

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

structure Ready (w : Wharf M) (v : Viewer M) : Prop where
  key : Keystone (bare w v) (bareOffice w.st.F v)
  dock : Bare.Dock w.st v.lamp

/-- Bounded throughout the active years. -/
def Seen (s : Station I) (v : Viewer M) (p : Sheet M.N Idle) :=
  ∃ c, ∀ᶠ i in s.U.f, len _ (v.obj p.box i) ≤ c

variable {t : Term I Idle}

/-- Use at bare displacement. -/
structure Solved [Serre.Available.{0}] (s : Station I) (v : Viewer M)
    (c : Challenge M t) (x : Context M Idle) : Prop where
  start : Seen s v (x.sheet * t.sheet M)
  port (j) : Seen s v (x.sheet * c.port j)
  dest (k) : Seen s v (x.sheet * c.dest k)
  good : c.Solved (v.reader s.U) x

/-- Enough positive tests with licensed supports. -/
structure Trials [Serre.Available.{0}] (w : Wharf M) (v : Viewer M)
    (d : Shifts I Idle) (c : Challenge M t) (a : Stair M) : Prop where
  start : (bare w v).TermOK t
  aim (k) : (c.aim k).Uses w.st.U w.region
  via (j k) : (c.via j k).Uses w.st.U w.region
  stair : a.Ready w.st w.roles t.text
  solves : ∀ᶠ n in atTop, a.Cash w.st (d t.tag n) →
    Solved w.st v c (a.sample (d t.tag n)).ctx

/-- A reversal on the stair, with residual *exactly* zero at viewer (starting at unit). -/
def Lifted (w : Wharf M) (v : Viewer M) (c : Challenge M t) (a : Stair M) :=
  ∃ e : Entry I Idle, a.Cash w.st e ∧ (e+t.tag).width = 0 ∧
    let x := (a.sample e).caster
    ∃ f : Pulse M (together x.text t.text), (bare w v).Switch (x.tag+t.tag) f ∧
    ∃ y : ∀ j, Shot M (x.sheet M * c.port j).box,
      (∀ j, (y j).Uses w.st.U w.region) ∧
      ∀ k, ∀ᶠ i in w.st.U.f,
        v.map ((toPair f).seq ((c.aim k).wl (x.sheet M).box) -
          ∑ j, (y j).seq ((c.via j k).wl (x.sheet M).box)) i = 0

/-- Mint usable at any zero fee, fixed before annual row choices. -/
def Press (w : Wharf M) (v : Viewer M) :=
  ∀ r, ThinZone w.st.U r →
  ∃ f : ∀ i Y, M.Mask i → EntryCoin M i Y,
    ∀ Y x, (bare w v).TermOK ⟨Y,x⟩ → x.width = 0 →
      ∀ g : Pulse M Y, (∀ᶠ i in w.st.U.f, g i = f i (Y i)) →
        (bare w v).Switch x g ∧ (Pulse.shot g).Uses w.st.U (fun i => (r i)ᶜ)

class Diode : Prop where
  clears {I : Type} {M : Machine I} [Serre.Available.{0}]
      {w : Wharf M} {v : Viewer M} :
    Ready w v → ∃ d, NearZero (bare w v) d ∧
      ∀ {t} (c : Challenge M t) (a : Stair M), Trials w v d c a → Lifted w v c a
  press {I : Type} {M : Machine I} {w : Wharf M} {v : Viewer M} :
    Ready w v → Press w v

end OAI.NumberTheory.Langlands.LatticeModifications.Littoral
