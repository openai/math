module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Carousel

/-! A direct formulation of the MS cell hypotheses (weakened via the
precise set of test arcs/scalar slot profiles needed). Sufficient for `Carousel`.

This formulation does not even require uniformity of the scalar
aperture duration in the epoch. Uniformity will follow from
the two depth bounds.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet Elementary

namespace Lantern

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]

/-- An offset arc [a,b) in [0,e). -/
structure Segment (e : Amp) where
  a : ℝ
  b : ℝ
  apos : 0 ≤ a
  lt : a < b
  ble : b ≤ e.val

variable {S : RankPP Mat} {d : ℝ} {l : Label K C}
variable {e A : Amp} {I : Finset ℤ}

def Segment.set (s : Segment e) := Set.Ico s.a s.b

def Segment.arc (s : Segment e) (i : ℤ) : Arc where
  set := Set.Ico (tick e i s.a) (tick e i s.b)
  interval := Set.ordConnected_Ico
  bounded := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal Set.Ico_subset_Icc_self isClosed_Icc)

def patchwork (s : Segment e) (x : I → Level A) : Profile Unit :=
  ∑ i : I, strip (s.arc i) ⊤ (age (x i))

/-- Scalar slot on these legs. -/
def panel (W : Wire K ℤ S d) (t : ℤ) (s : Segment e) (x : I → Level A) :=
  W.scalar (.single t (patchwork s x))

def charge (s : Segment e) (i j : ℤ) :=
  ∫ z in s.set, contact e i j z

/-- Large-depth aperture cost for scalar slots on a finite disjoint
family of offset segments. -/
def Aperture (W : Wire K ℤ S d) (t : ℤ) (V : ℝ → S.Window)
    (e A : Amp) (I : Finset ℤ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ι → Segment e),
    (Pairwise fun i j => Disjoint (s i).set (s j).set) →
    let panel := fun (x : ι → I → Level A) =>
      W.scalar (.single t (∑ i, patchwork (s i) (x i)))
    ∀ x y, ∀ᶠ H in atTop,
      d * overlap (V H) (panel x) (panel y) =
      d * overlap (V H) (panel (x ⊓ y)) (panel (x ⊓ y)) +
      ∑ i, clash (fun j k : I => charge (s i) j k) (x i) (y i)

/-- Subquotient interval identification (just on required expressions).
Length shift by rank of the lower bound of the interval. -/
structure Lens (X Y : Room) (b : ℝ) where
  hit : X.U → Y.U → Prop
  meet : ∀ {x y u v}, hit x u → hit y v → hit (x ⊓ y) (u ⊓ v)
  rk : ∀ {x u}, hit x u → rk x = rk u + b

/-- One reading, possibly in larger windows.
Slots specialized in lattice with MS length units.

* Frame: reading summands. Need only directness and splitting
  on scalar slots, the single-leg part rule, and footprints.
* Layers: specializations and summands descend to the two
  shorter-duration windows via depth translation.
  No need to require coherence between different cuts.
* Pair: depth bounds for a single matched scalar pair.
-/
structure Reading (W : Wire K ℤ S d) (t : ℤ) (V : ℝ → S.Window)
    (J : Links C) (F : Palette l) (A : Amp) (I : Finset ℤ) (s : Segment e) where
  room : ℝ → Room
  low : ∀ H, ℝ → (room H).U
  sp : ∀ H, S.pred Mat.one → (room H).U
  mono {H} : 0 ≤ H → Monotone (sp H)
  size {H} : 0 ≤ H → ∀ x y, rk (sp H x ⊓ sp H y) = d * overlap (V H) x y
  frame : ∀ H, (I → F.Part) → (room H).U
  direct {H} : 0 ≤ H → ∀ b : (room H).U, ∑ o, rk (b ⊓ frame H o) ≤ rk b
  split {H} : 0 ≤ H → ∀ x : I → Level A,
    ∑ o, rk (sp H (panel W t s x) ⊓ frame H o) = rk (sp H (panel W t s x))
  part {H} : 0 ≤ H → ∀ o (i : I) (a : Level A),
    sp H (panel W t s (ping i a)) ⊓ frame H o ≤
    sp H (W.X t (s.arc i) (F.patch (o i)) (age a))
  link : ∀ o, frame 1 o ≠ ⊥ → Reaches J F o
  lower {H h} : 0 ≤ h → h ≤ H → ∃ g : Lens (room H) (room h) 0,
    (∀ z, g.hit (sp H z ⊓ low H h) (sp h z)) ∧
    (∀ o, g.hit (frame H o ⊓ low H h) (frame h o))
  upper {H h k} : 0 ≤ h → 0 ≤ k → h+k = H →
    ∃ g : Lens (room H) (room k) (rk (low H h)),
      (∀ z, g.hit (sp H z ⊔ low H h) (sp k z)) ∧
      (∀ o, g.hit (frame H o ⊔ low H h) (frame k o))
  pair {H} : 0 ≤ H → ∀ (i j : I), i ≠ j → ∀ x y : I → Level A, Spots i x y → Spots j y x →
    let lo := contact e i j s.a
    let hi := contact e i j s.b
    let a := dif (x i) (y i)
    let b := dif (y j) (x j)
    let slot := fun z : I → Level A => sp H (panel W t s z)
    slot x ⊓ low H (min H (max (b*lo - a*hi) 0)) ≤ slot y ∧
    slot x ⊓ slot y ≤ slot (x ⊓ y) ⊔ low H (min H ((a+b)*hi))

/-- Wire hypotheses on a single wire, at a single active epoch,
with finitely many bands and an age cap under the strict capacity bound. -/
def Visible (W : Wire K ℤ S d) (t : ℤ) (V : ℝ → S.Window)
    (l : Label K C) (J : Links C) (e A : Amp) (I : Finset ℤ) : Prop :=
  Aperture W t V e A I ∧
  ∀ F : Palette l, ∃ δ > 0, ∀ s : Segment e, s.b - s.a < δ →
    Nonempty (Reading W t V J F A I s)

/-- MS def:packet-F9-input hypotheses (restricted tests). -/
structure Postulates {M : WordKit} (B : Input K ℤ M) (l : Label K C) (D : Ports C) where
  window : ℤ → D.Place → ℝ → M.Window
  scale : ∀ t v H, 0 ≤ H → (window t v H).scale = H
  pays : ∀ t (s : Finset D.Place) (H : s → ℝ), (∀ v, 0 ≤ H v) →
    (B.gauge t).Pays (fun v : s => D.wt v) (fun v => window t v (H v))
  visible : ∀ v A I n, 1 < I.card → 2 ≤ n → capacity (D.e v) A I < stationSize n →
    ∀ t, Visible (B.wire n) t (fun H => window t v H (stationWord n))
      l (D.links v) (D.e v) A I

end Lantern
end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
