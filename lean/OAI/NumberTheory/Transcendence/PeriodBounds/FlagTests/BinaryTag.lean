module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PointwiseBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.BalancedProducts

/-!
# A binary tag

Retagging modulo vanishing errors (*Arithmetic estimates* B16 proof; *p-adic Schanuel*).
`coldPost` uses benchmark coordinates. Both price and volume.

As in TensorArrays.Quotation, Conjecture.Template.Bin, FlagTests.Ticket + CircuitCosts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open ExactCosts OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice OAI.NumberTheory.Transcendence.PeriodRelations.Score Filter Topology
open GHZ (Tile Bin)

/-- Explicit one-bit tag at any chosen site (arbitrary
local identification of ports; see `local_of_color`). -/
@[implicit_reducible]
def bit {l r : PortLayout} (e : r.port ≃ l.port) (he : r.net.Local l.net e) (y : ℝ) :
    Bin l r :=
  let b := Bin.trim l y
  { b with
    inR := b.inR ∘ e
    injR := b.injR.comp e.injective
    localR := fun i _ _ h => b.localR i (he i h)
    tagR := fun _ => b.tagR _ }

@[implicit_reducible]
def Booth.bitChoice {ι : Type} {m : ValuedScale ι} {X : Safe m}
    (x z : Track X) (e : ∀ i, (z.tile i).gen.portLayout.port ≃ (x.tile i).gen.portLayout.port)
    (he : ∀ i, (z.tile i).gen.portLayout.net.Local (x.tile i).gen.portLayout.net (e i))
    (y : ι → ℝ) (h : Cap m.U (fun i => |y i| / m.step i)) :
    Booth x z where
  bin i := bit (e i) (he i) (y i)
  rad := (x.rad.bothMax h).of_le fun i => by
    simp only [max_div_div_right (m.step_pos i).le]
    exact div_le_div_of_nonneg_right (Bin.rad_trim ..) (m.step_pos i).le
  sites := by
    obtain ⟨c,hc⟩ := x.sites
    exact ⟨c+2,hc.mono fun _ h => (PortLayout.card_sites_prodAB ..).trans
      (Nat.add_le_add h (atom_sites_card ..))⟩

section
variable {X : Type} [Fintype X] [Nonempty X] (p q : Tile X)
  (a : Bin p.gen.portLayout q.gen.portLayout) (s : ℝ)

def postPrice (o : Wheel) (h : ℝ) : ℝ :=
  Real.log (o.face (ticker p q a o.fire o.t s) h)

def coldPost (v : Tensor.Flat.Profile) (d : Side) (h : ℝ) : ℝ :=
  fee v (a.dst.scene (d.hub h) X) (vec (a.gen p q).mat) (fun i => a.score p q s i.2)

end

structure FlagTransfer : Prop where
  retag {X : Type} [Fintype X] [Nonempty X] (p q : Tile X)
      (a b : Bin p.gen.portLayout q.gen.portLayout) (s : ℝ) (o : Wheel) :
    let cost := 4 * (2 * max a.dst.rad b.dst.rad + o.t)
    (∀ h, postPrice p q a s o h - postPrice p q b s o h ≤ cost) ∧
      bid p q a s o - bid p q b s o ≤ cost
  frost {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {S}
      (D : Roof K S) {X : Type} [Fintype X] [Nonempty X]
      (p q : Tile X)
      (hp : InMat D.bench.incl.fieldRange p.gen.mat)
      (hq : InMat D.bench.incl.fieldRange q.gen.mat)
      (a b : Bin p.gen.portLayout q.gen.portLayout) (s : ℝ) (d : Side) :
    let cost := 4 * (2 * max a.dst.rad b.dst.rad)
    let v := D.bench.z
    (∀ h, coldPost p q a s v d h - coldPost p q b s v d h ≤ cost) ∧
      a.ice p q s v d - b.ice p q s v d ≤ cost
  fade {ι : Type} {w : ValuedScale ι} (m : ι → PortLayout)
      (h : Cap w.U (fun i => (m i).rad / w.step i)) :
    Tendsto (fun i => (m i).rad) w.U (𝓝 0)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
