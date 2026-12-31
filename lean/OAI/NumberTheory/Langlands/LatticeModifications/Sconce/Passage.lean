module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Day.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Glow

/-!
# Passage to prelimit readings

A proof boundary with the seller service/Vital tenor. Need readings
consistent with deep well fees and dropping to Arrived touches.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce


open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

/-- At scalar H, the envelope on E already buys the Home poses with physical hits. -/
def Panes.Reflects {h : Hall u l} [Serre.Available.{0}] (m : Panes h)
    (P : Reserve) (t : ℝ) (E : Set h.sky) (H : ℝ) : Prop :=
  ∀ s ∈ h.home, (∀ᶠ y in s.f, ∃ r : h.q.Pair, NearPair r y.2 ∧ m.Hit t r) →
    (h.tone P).bears ((h.tone P).env E fun _ => H) s H

namespace Hall
variable {h : Hall u l}
namespace Day
open Crochet Insertion
variable (d : h.Day) {X Y : d.D.Rig}

abbrev wires (r : h.q.Pair) :=
  Rise.strings (g := h.g) (z := h.z) h.g.base (fun _ => r)

abbrev label (r : h.q.Pair) :=
  Rise.label (g := h.g) (z := h.z) (fun _ => r)

abbrev bill (hx : d.k.on X) (Q : Reserve) (s : h.sky) :=
  fun t => (d.ward hx Q).fee t s

abbrev quote' (z : X.Fingers) := fun e => d.θ * z.eval e

structure Passage (n : d.Bir) : Prop where
  down {X Y : d.D.Rig} (r : X.Arrow Y) (hx : d.k.on X) (hy : d.k.on Y)
    (Q) (s : h.sky) (e) :
    d.bill hy Q s (r.transplant.fee e) = d.bill hx Q s e

  steps {X Y : d.D.Rig} (r : X.Arrow Y) (hy : d.k.on Y) (Q) (s : h.sky)
    {U} (near : U ∈ 𝓝 (d.bill hy Q s)) :
    ∀ᶠ x in s.f, ∃ (p : h.q.Pair) (z : Y.Fingers), NearPair p x.2 ∧ d.quote' z ∈ U ∧
      (∀ e b, n.tells Y e b → d.quote' z e = b.height (wires p) (label p)) ∧
      (∀ (m : Panes h) c, m.Hit (d.θ*c) p → d.Aroma X m c x (r.drop z))

variable {d} {n : d.Bir}

lemma Passage.attests (pass : d.Passage n) (hy : d.k.on Y) (Q) :
    (d.ward hy Q).Attests h.home := by
  intro s _
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨_,_,z,-,hz,-⟩ := (pass.steps (Y.prompt le_rfl) hy Q s hu).exists
  exact ⟨_,hz,z,rfl⟩

namespace Packet

variable (a : d.Packet)

def panes (U : a.r.Labels) (τ : ℝ) : Panes h :=
  ⟨a.r.length,a.r.coast,U, τ / (a.r.length + 1 : ℝ)⟩

/-- One sale. -/
structure Sale where
  U : a.r.Labels
  τ : ℝ
  slope : ℝ
  c : ℝ
  b : Baste a.I
  Y : d.D.Rig
  r : a.X.Arrow Y
  g : Y.Notes
  f : Y.farm.Print b.knot

namespace Sale
variable {a} (s : a.Sale)

abbrev m := a.panes s.U s.τ
lemma on : d.k.on s.Y := d.k.up a.on ⟨s.r⟩

abbrev κ := s.c * s.b.κ
abbrev cap := s.r.transplant.fee a.e + s.slope • s.g

abbrev Ticket (x : h.Blaze) (n : d.Bir) :=
  Ordnance.Ticket a.r (d.book n) s.U a.w (d.L a.on x.Q) a.e s.slope (s.τ * s.c)
    s.c a.prize s.r s.g s.f

abbrev roast (x : h.Blaze) := s.f.roast h.home (d.ward s.on x.Q)

variable [Serre.Available.{0}]

structure Ready (x : h.Blaze) (n : d.Bir) (H v δ : ℝ) : Prop where
  tiny (z : a.X.Fingers) : d.quote' z a.e ≤ H/4
  margin : Margin δ v (h.σ * a.prize) (h.g.shape h.g.base).dim
  pos : 0 < s.c
  slope : 0 < s.slope
  short : d.θ * s.c ≤ H/4
  shallow : d.θ * (s.slope * (s.τ*s.c)) ≤ H/4
  stake : 0 < s.b.κ
  ticket : s.Ticket x n
  serves : Serves x a.w d.θ s.c (d.Aroma a.X s.m s.c) s.b H (δ^2 * s.b.κ)
  paid : (d.ward s.on x.Q).PaidUpThrough (h.tone x.Q) h.home s.cap

end Sale
end Packet

variable [Serre.Available.{0}]

/-- Well seed:
sufficiently short durations pay up through the fee plus sloped well sum,
simultaneously on any new stage and for any choice of tells. -/
def Wick (d : h.Day) (n : d.Bir) : Prop :=
  ∀ (x : h.Blaze), h.Flash x.Q →
  ∀ (a : d.Packet) v B, a.Live x n v B →
  ∀ τ > 0, ∀ δ > 0, ∀ J > 0,
    ∃ (U : a.r.Labels), a.r.WellRead U ∧
      (∀ i, (d.book n).μ ((U i)ᶜ) ≤ δ) ∧ (a.panes U τ).Clear ∧
    ∃ t, 0 < t ∧ t ≤ J ∧ Till.Cash t ∧
      ∀ᶠ duration in 𝓝[>] 0,
        ∀ {Y} (r : a.X.Arrow Y) (hy : d.k.on Y) {g : Y.Notes},
          Welled a.r (d.book n) U duration g →
          (d.ward hy x.Q).PaidUpThrough (h.tone x.Q) h.home
            (r.transplant.fee a.e + t • g)

end Day
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
