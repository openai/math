module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Horizon
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Iris.Tail

/-! High and low panels and an annual invoice. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac
namespace Parade
open Filter

open PIT Rees Pane

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Machine I} {p : Lamps B} {d : WheelDial U p}
variable {V : Type} {E : V → V → Type} {A : Type} [GeneralizedBooleanAlgebra A]
  {μ : A → ℝ} {Ω : A}

variable (s : Scope μ Ω)

structure Invoice (P : Parade E A d) where
  hi (v : V) : s.Board (P.loom.obj v)
  lo (v : V) : s.Board (P.loom.obj v)
  ports (v : V) : Ports (Yarn.lamps (bulbs p) s.R.T)
  map {v w : V} : E v w → ∀ y, Mor (ports v y).X (ports w y).X

namespace Invoice

variable {s} {P : Parade E A d} (i : P.Invoice s)

abbrev window : Track E (s.glow (wheel U p)).world where
  obj v := (i.ports v).base (s.R.U.prod U)
  map e := (s.glow (wheel U p)).fuse.map (i.map e)

abbrev bill : Track E (s.court U p) where
  obj v := pixel (s.R.U.prod U) (i.ports v)
  map e := PIT.flash (s.R.U.prod U) _ _ (i.map e)

structure Billed (c : Clock) (j : ℚ) : Prop where
  ready (v : V) : (P.chest v).Ready μ j
  horn (v : V) : ∃ H ≥ 0, ∀ᶠ t in s.R.U.f, ∀ m,
    i.lo v t m ≤ i.hi v t m ∧
    (P.chest v).cabin.Horn c j (s.cell m) t.1 H (i.hi v t m) (i.lo v t m)
  high {v w} (e : E v w) (k : s.R.Pick) :
    Covers s k (fun t => (P.loom.map e).push (i.hi v t (k t))) (fun t => i.hi w t (k t))
  low {v w} (e : E v w) (k : s.R.Pick) :
    Covers s k (fun t => (P.loom.map e).push (i.lo v t (k t))) (fun t => i.lo w t (k t))
  matches_ : ∃ e : (s.scene P.loom).Iso i.window, ∀ v,
    (e.app v).hom.push (s.foil (i.hi v)) = (i.ports v).hi (s.R.U.prod U) ∧
    (e.app v).hom.push (s.foil (i.lo v)) = (i.ports v).lo (s.R.U.prod U)

abbrev chamber (v : V) : Chamber s d where
  Y := P.loom.obj v
  cabin := (P.chest v).cabin
  high _ := i.hi v
  low _ := i.lo v

namespace Billed

variable {i} {c : Clock} {j : ℚ} (b : i.Billed c j)
include b

lemma lit (v : V) : (i.chamber v).Lit c j where
  iso := (b.ready v).stable.iso
  fenced := (b.ready v).prism_ready.fenced
  horn := by
    obtain ⟨_,a,t⟩ := b.horn v
    exact ⟨_, a, t.mono fun _ h m => (h m).2⟩

lemma hooks (v : V) : (P.chest v).Hooks c s j (i.hi v) := by
  obtain ⟨_,_,t⟩ := b.horn v
  exact t.mono fun _ h m => (h m).2.high

lemma bead_le (v) (k) : s.bead k (i.lo v) ≤ s.bead k (i.hi v) := by
  obtain ⟨_,_,t⟩ := b.horn v
  exact s.lens_mono k (t.mono fun _ h => (h _).1)

lemma split [(wheel U p).U.CI] (v) {q} (grid : c.Timed j q) :
    (s.send (P.chest v).cabin.icon).push (P.bound s q 0 v) ⊔ s.foil (i.lo v) = s.foil (i.hi v) ∧
    (s.send (P.chest v).cabin.icon).pull (s.foil (i.lo v)) ⊓ P.bound s q 0 v =
      P.bound s q d.W v := by
  apply s.signal
  intro k
  let w : Iris s := ⟨k,c,j,q,grid⟩
  exact ⟨w.tail_top (b.lit v) (b.ready v).prism_ready (b.bead_le v k),
    w.tail_low (b.lit v) (b.ready v).prism_ready⟩

end Billed
end Invoice
end Parade
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
