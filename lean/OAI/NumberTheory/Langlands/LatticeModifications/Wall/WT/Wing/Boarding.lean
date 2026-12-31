module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Appointment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Pass.Tented

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace WT
open Lamp Mint

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a : ℕ} {d : Dial S σ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ} {x : Input S i a}

variable {Y : Node R.k}
    {Q : Post B τ Unit Y}
    {b : B.ChartBook τ}
    {f : Chord (A.usingLabels B.D) σ B τ}

/-- One side of a recut session of comparison. -/
structure Wing (A : Ordnance S) (d : Dial S σ) (i : R.I)
    (Q : Post B τ Unit Y) (b : B.ChartBook τ)
    (f : Chord (A.usingLabels B.D) σ B τ)
    (a : ℕ) where
  year : Years S a (A.usingLabels B.D).floor
  shift : ℤ
  path : Y.Roof (year.2.1.node i Unit)
  door : Post.Door A (daily (A.usingLabels B.D) d i year) Q f shift path
  valid (y : Years S a (A.usingLabels B.D).floor) :
    (daily (A.usingLabels B.D) d i y).Valid ((A.usingLabels B.D).alcove d)
  admitted : Q.Valid b

namespace Wing
variable (w : Wing A d i Q b f a)

abbrev port := daily (A.usingLabels B.D) d i w.year
abbrev passes := Post.Pass A w.port Q f w.shift w.path

def entry (e : (S.profile i).Aux → ℕ) (x : Input S i a) : Y.E :=
  w.path.pull (w.year.2.1.legend i e x)

variable (u : Plan (A.usingLabels B.D) d i j e x)

structure Pass where
  reaches : u.year ≤ w.year
  via : w.port.cells
  cell : Q.cells
  step : u.Taking reaches via
  door : Post.Door (B := A.usingLabels B.D) (A.usingLabels B.D) (daily _ d _ u.year) w.port
    (.refl ..) 0 (u.path reaches)
  inward : w.passes via cell


lemma board [Subsingleton R.I] [HomeAPI R]
    (a0 : (A.usingLabels B.D).WTReady) (d0 : d.Valid) (h : u.year ≤ w.year) :
    Nonempty (w.Pass u) := by
  have := (w.valid w.year).soon
  have := w.admitted.soon
  obtain ⟨via,⟨s⟩⟩ := ((u.advance a0 d0 h).pass u.cell).exists
  obtain ⟨cell,⟨t⟩⟩ := (w.door.pass via).exists
  exact ⟨h,via,cell,s,u.advance a0 d0 h,t⟩

def tests (z : B.D.CoinProbe) :=
  u.offer.CanTest z.V z.plaque ∧ w.port.Tests z ∧ Q.Tests z

lemma fine : ∀ᶠ z in B.D.fine, w.tests u z :=
  (w.valid u.year).tests.and ((w.valid w.year).tests.and w.admitted.tests)

namespace Pass

variable {w u} [CarryAPI R.toGround] [ReelLegible R] (p : w.Pass u)

def midway :=
  p.step.carry (w.valid w.year) (ξ := u.year.2.1.legend i e x)
    (η := w.year.2.1.legend i e x) (u.reached p.reaches) u.recipe

def place : Q.Recipe j (w.entry e x) p.cell :=
  p.inward.carry w.admitted (η := w.entry e x) (ξ := w.year.2.1.legend i e x) rfl p.midway

def lift : Offer.Carry A u.offer p.place.offer f w.shift (w.tests u) :=
  ((p.inward.bag w.door (w.valid w.year) w.admitted (η := w.entry e x)
    (ξ := w.year.2.1.legend i e x) rfl p.midway).narrow
      (q := w.tests u) (fun _ h => h.2)).after
    ((p.step.bag p.door (w.valid u.year) (w.valid w.year)
      (ξ := u.year.2.1.legend i e x) (η := w.year.2.1.legend i e x)
      (u.reached p.reaches) u.recipe).narrow (q := w.tests u)
      (fun _ h => ⟨h.1,h.2.1⟩))

end Pass
end Wing
end WT
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
