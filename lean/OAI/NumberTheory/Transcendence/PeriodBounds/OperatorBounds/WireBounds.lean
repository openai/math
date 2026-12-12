module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SingleSite
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Basic

/-!
# Statement: bounds for wires

Both places. Handles arbitrary dimension caps including thin.
Wires at one site (real placement coordinate, bounded temperature)
are compatible with splitting into blocks. The origin case is
site coordinate zero.

Adapted from Schanuel.Presentation.CellMaps, PeriodBounds.TensorArrays.Basic and AtomicWire.
Further credits as in sources.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice TensorArrays
open Filter Matrix

namespace AtomicWire

structure OnSite (f : ValuationType) (y : ℝ) : Prop where
  /-- Change of basis (or indeed arbitrary matrix) transfers to
  the cloud leg. `E` appears via its transpose. -/
  transfer (X Y : Type) [Fintype X] [Fintype Y] (g : Gen X) (h : Gen Y)
    (hg : AtomicWire y g) (hh : AtomicWire y h)
    (M : Matrix Y X ℂ) (a : ℝ) (hm : f.On M a) :
    ∃ E, M * g.mat = h.mat * E ∧ f.On Eᵀ a ∧
      (InMat f.K M → InMat f.K E)
  /-- Can stack any family (and padding)
  on one site; this itself produces a wire in split coordinates. -/
  split (I : Type) [Fintype I] (X : I → Type) (g : ∀ i, Gen (X i))
    (hg : ∀ i, AtomicWire y (g i)) :
    let Tags := Stamp (fun i => (g i).portLayout)
    (∃ s : Tags, s.AllAt {y}) ∧ (∀ s : Tags, s.AllAt {y} → AtomicWire y (s.stack g))
  /-- Tagged pair with identity (one cloud site). Applies to *any*
  wire G in split coordinates; in particular stack of two wires using
  any full tag at this site (via `split` then `AtomicWire.rows`). Also when
  dimensions vanish. -/
  pair (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq Y]
    (G : Gen (X ⊕ Y)) (h : Gen Y)
    (hG : AtomicWire y G) (hh : AtomicWire y h)
    (M : Matrix Y X ℂ) (t : ℝ) (hm : f.On M (Real.exp t))
    (c : ℂ) (hc : f.v c ≤ Real.exp (-t)) :
    ∃ E, fromCols (c • M) 1 * G.mat = h.mat * E ∧
      f.On Eᵀ (Real.sqrt 2) ∧
      (InMat f.K M → c ∈ f.K → InMat f.K E)
  /-- Scaling choice, arch exact is the positive real. -/
  scale (t δ : ℝ) (hδ : 0 < δ) :
    ∃ c ∈ f.K, Real.exp (t - δ) ≤ f.v c ∧ f.v c ≤ Real.exp t ∧
      (f = .arch → c = Real.exp t)
  /-- In particular isometric embeddings and adjoints qualify. -/
  isometry (hf : f = .arch) (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix Y X ℂ) (hm : Mᴴ * M = 1) :
    f.On M 1 ∧ f.On Mᴴ 1

variable {ι : Type}

structure Laws [Hot] (C : PriceSystem ι) (y : ι → ℝ) (hy : C.Site y) : Prop where
  price (d : Bulk ι) (X : Frame ι) (dx : C.Width d X) :
    (C.wireLat dx hy).Good ∧ vol (C.wireLat dx hy) = 0
  any (d : Bulk ι) (X : Frame ι) (dx : C.Width d X)
    (g : ∀ i, Gen (X i)) (h : ∀ i, AtomicWire (y i) (g i)) :
    (briq dx hy h).scroll.lat C = C.wireLat dx hy
  tariff (X Y : Frame ι) (M : Mats Y X) (r : ℝ) :
    ((∀ᶠ i in C.U, C.fire.On (M i) (Real.exp (r / C.t i))) → C.Tariff M r) ∧
    ((∀ᶠ i in C.U, C.fire.On (M i) 1) → AdmissibleGate.Tight C.mood M)
  arrow (d : Bulk ι) (X Y : Frame ι) (dx : C.Width d X) (dy : C.Width d Y)
    (M : Mats Y X) (r : ℝ) (h : C.Tariff M r) :
    (C.wireLat dx hy).Arrow (shift (C.wireLat dy hy) r) M
  /-- Orthogonal subspaces and quotients (even retracts by tight maps). -/
  retract (d : Bulk ι) (X Y : Frame ι) (dx : C.Width d X) (dy : C.Width d Y)
    (i : Mats Y X) (p : Mats X Y) (h : ∀ j, p j * i j = 1)
    (hi : AdmissibleGate.Tight C.mood i) (hp : AdmissibleGate.Tight C.mood p) :
    ((∃ epi, (C.wireLat dy hy).push X p epi = C.wireLat dx hy) ∧
      (∃ mono, (C.wireLat dy hy).pull X i mono = C.wireLat dx hy))
  wire (X : Reg ι) :
    C.wireLat (cap_dim C.U X) hy = (Scroll.wire C.mood X y hy).lat C

end AtomicWire

/-- Wires, including the origin by specialization to site zero
(`ValuedScale.site_zero`). -/
def AtomicWireTheory : Prop :=
  (∀ f y, AtomicWire.OnSite f y) ∧
  (Hot ∧ ∀ [Hot] (ι : Type) (C : PriceSystem ι) y h, AtomicWire.Laws C y h)

end OAI.NumberTheory.Transcendence.PeriodBounds
