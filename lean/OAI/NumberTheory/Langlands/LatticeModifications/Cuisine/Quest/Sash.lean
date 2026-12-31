module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Baton
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof.Relay

/-!
# Baton stock lifts through bijective sampling; payments descend.

`Sash.exists_of` stocks a baton which passes payments to the batons down
the rows (unchanged arity; crucial for cube comparisons).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Sleeve Supply Filter

variable {I J : Type} {M : Machine J} {U : UFrame I} {B : I → Type}
    (w : Woof J U B)

abbrev Batons (M : Machine J) := ∀ i, Baton (w.machine M i)

def Sash (bat : Baton M) (b : Batons w M) :=
  ∀ i u, bat.allows (w.toYear i u) = (b i).allows u

def InOrder : Prop :=
  Function.Bijective (fun x : Σ i, B i => w.toYear x.1 x.2)

namespace Sash

variable {w} {bat : Baton M} {b : Batons w M}
    {s : Station J} {x : Qty}

lemma exists_of (order : InOrder w) (b : Batons w M) :
    ∃ bat, Sash w bat b := by
  let e := Equiv.ofBijective _ order
  let P j := ButtonPass (M.R j)
  let g (iu) : P (e iu) := (b iu.1).allows iu.2
  exact ⟨e.piCongrLeft P g, fun i u => e.piCongrLeft_apply_apply P g ⟨i,u⟩⟩

lemma stock (h : Sash w bat b) (hw : w.Holds s.U)
    (hs : ∀ᶠ i in U.f, (b i).Stock (w.station s i) x) : bat.Stock s x := by
  intro Y reserve steps
  rw [hw.iff]
  filter_upwards [hs, hw.usage reserve, hw.iff.mp steps] with i stock hr hg
  simp only [h i]
  exact stock (w.read Y i) hr hg

lemma paid (h : Sash w bat b) (hw : w.Holds s.U)
    {n : ℕ} {Y : Fin n → J → Tokens} {E : Battery M}
    {f : ∀ k, StepOp (Y k) E} (p : bat.Paid s x f) :
    ∀ᶠ i in U.f, (b i).Paid (w.station s i) x (w.steps f i) := by
  have se := hw.setup (Eventually.of_forall fun _ => rfl) p.setup
  have st := eventually_all.mpr fun k => hw.iff.mp (p.steps k)
  filter_upwards [se, st, hw.iff.mp p.runs] with i setup steps runs
  refine ⟨setup, steps, ?_⟩
  simp only [h i] at runs
  exact runs

end Sash

/-- Row payments that carry a `RunsFee` guarantee can relay it. -/
lemma relay
    {w : Woof J U B} {s : Station J} {D ι : Type} [AddCommGroup D]
    {p : Lamps M} {d : Duplex p D} {h : Heading D ι}
    {n : ℕ} {Y : Fin n → J → Tokens} {E : Battery M}
    {f : ∀ k, StepOp (Y k) E}
    {bat : Baton M} {b : Batons w M} {x : Qty} {y : D}
    (hw : w.Holds s.U) (hs : s.Adjusted) (rates : d.Rates s h) (peer : d.Peer s h)
    (sash : Sash w bat b)
    (paid : bat.Paid s x f) (quiet : Quiet s Y)
    (rows : ∀ᶠ i in U.f, (b i).Paid (w.station s i) x (w.steps f i) →
      Quiet (w.station s i) (w.words Y i) →
      RunsFee (w.station s i) (w.station s i).Open (w.duplex d i) h x y
        (fun k => Op.ofStep (w.steps f i k))) :
    RunsFee s s.Open d h x y (fun k => Op.ofStep (f k)) := by
  have setup : Schedule.SetUp s ⟨x,fun _ => x,y⟩ Y E := by
    obtain ⟨a,b',c,d,e,g⟩ := paid.setup; exact ⟨a,b',c,d,e,g⟩
  refine ((peer.fixed_iff hs rates setup).mp (hw.footlights hs.pad ?_)).2
  filter_upwards [rows, sash.paid hw paid, hw.quiet.mp quiet] with i r p q
  exact (r p q).fixed q

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
