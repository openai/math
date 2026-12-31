module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Flightplan
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Turnstile
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Stride

/-!
# Ticket playbills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

namespace Theater.Wave

variable (w : h.Wave)

def grad (c : Cast Z) (T : X.Tickets b h.Seat) (i) (s : h.Seat i) :=
  T i s (c.tint (w.starts i s)) (c.tint (w.notes i s))

def batch (c : Cast Z) (T : X.Tickets b h.Seat) : X.Vox b :=
  fun i => (w.seats i).sup (w.grad c T i)

end Theater.Wave

def Role.Mint.sail {s t : Tint} (m : X.Mint b N) (low : s ≤ t)
    {z} (hz : z ∈ N.cone) : Sail (X.aerial b) v where
  low := X.board b N s z
  high := X.board b N t z
  cheap := m.track (N.goodCone.toWing hz) _
  dear := m.track (N.goodCone.toWing hz) _
  ordered := m.mono low (N.goodCone.toWing hz)

def Role.Mint.crossing {s t : Tint} (m : X.Mint b N) (h : Theater N v) (low : s ≤ t) :
    Crossing (X.aerial b) v (Stop (Ax S)) where
  center := m.sail low h.center
  side e := m.sail low (h.jog e)

/-- Raw batches through H, paid at cheap calls through H
and dear calls through H plus an extra fee `#slots * D.P`. -/
def Role.Run (m : X.Mint b N) (D : Program) (c : Cast Z)
    (w : h.Wave) {s t : Tint} (low : s ≤ t) (x : X.Vox b) :=
  (∃ r, (X.aerial b).Rated v D.H r x) ∧
  ∃ q, ((X.aerial b).sound v).Shows x q ∧
    Landed (m.sail low h.center) D.H (Z.card * D.P) q ∧
      ∀ {ρ}, w.Playing c ρ → ∀ p : Flightplan (Ax S) h.step D ρ,
        ∀ {u e}, p.Allows u e →
          Ride (m.crossing h low) (stops Z) p.price D.H (Z.card * D.P) q u e

/-- Playbill of tickets, certified for usage at all required launches. -/
structure Role.Fire (D : Program) (c : Cast Z)
    (pitch : Pitcher h.Seat) (T : X.Tickets b h.Seat) : Prop where
  stall : X.Stall N
  mint : X.Mint b N
  vote : Voted D T pitch
  gilt : X.Gilt b D.H (X.board b N 0 h.z D.H) T
  run (w : h.Wave) {s t : Tint} (floor : Floor D s t) : w.Lit D c t →
    Run mint D c w floor.le (w.batch c T)

lemma Role.Fire.congr {p q : Pitcher h.Seat} {T W : X.Tickets b h.Seat}
    (f : Fire D c p T) (e : ∀ᶠ i in U.f, T i = W i)
    (pitch : ∀ᶠ i in U.f, ∀ s a, a ∈ X.A → p i s a = q i s a) :
    Fire D c q W where
  stall := f.stall
  mint := f.mint
  vote := by
    filter_upwards [e, pitch, f.vote] with i ei pi fi s
    rw [← ei]
    exact (fi s).change (pi s)
  gilt := by
    obtain ⟨_, showing, rated, g⟩ := f.gilt
    refine ⟨_, showing, rated, fun ε he => ?_⟩
    filter_upwards [g ε he, e] with i gi ei
    rwa [← ei]
  run w _ _ floor lit := by
    have same : ∀ᶠ i in U.f, w.batch c T i = w.batch c W i := e.mono fun i ei => by
      unfold Theater.Wave.batch Theater.Wave.grad
      rw [ei]
    obtain ⟨⟨r, rate⟩, x, ex, g⟩ := f.run w floor lit
    refine ⟨⟨r, ?_⟩, x, ex.congr same, g⟩
    filter_upwards [rate, same] with i ri ei
    rwa [← ei]

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
