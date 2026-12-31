module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Ports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.InterpolationAPI

/-! Cell hypotheses (MS Paper 8, Definition F9-input).

Start at P1 Elementary; add these data. The arc etc choices in the hypotheses are
for the purpose of *weakening* them: giving freedom in how to read.
Scale: P1 Station units, reverting to MS units in some formulae (e.g.
our finite Reading).
-/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

open MeasureTheory.Langlands
open TimeGroup ArithmeticIntersections.Packet Elementary

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]

/-- Test partitions of C. -/
structure Palette (l : Label K C) where
  Part : Type
  [finite : Fintype Part]
  cell : Part → Set C
  partition : ∀ c, ∃! t, c ∈ cell t
  jordan : ∀ t, JordanSet (mapOrZero l.mark (haarProb K)) (cell t)
  rep : Part → C
  here : ∀ t, rep t ∈ cell t
  patch : Part → Patch K
  pull : ∀ t, (patch t).set = l.mark ⁻¹' cell t

attribute [instance] Palette.finite

/-- Grid of narrow legs. -/
structure Grid (e : Amp) (I : Finset ℤ) where
  Col : Type
  [finite : Fintype Col]
  w : ℝ
  pos : 0 < w
  sum : ∑ _ : Col, w = e.val
  arc : Col → I → Arc
  length : ∀ a i, volume.real (arc a i).set = w
  inside : ∀ a i, (arc a i).set ⊆ band e i.val
  partition : ∀ i, ∀ x ∈ band e i.val, ∃! a, x ∈ (arc a i).set
  sample : Col → Level e
  close : ∀ a i, ∀ x ∈ (arc a i).set, |x - tick e i.val (sample a).val| ≤ w

attribute [instance] Grid.finite

variable {l : Label K C} {e A : Amp} {I : Finset ℤ}
  {S : RankPP Mat} {d : ℝ}

def age (x : Level A) : ℝ≥0 := ⟨_, x.property.1⟩

def blank (g : Grid e I) (a : g.Col) (x : I → Level A) : Profile Unit :=
  ∑ i, strip (g.arc a i) ⊤ (age (x i))

/-- Scalar slot covering a union of columns. -/
def cover (W : Wire K ℤ S d) (t : ℤ) (A : Amp) (g : Grid e I) (s : Finset g.Col) :=
  W.scalar (.single t (∑ a ∈ s, blank (A := A) g a ⊤))

/-- Unscaled pair overlap. -/
def overlap (V : S.Window) (x y : S.pred Mat.one) :=
  V.dst.len (V.sp x ⊓ V.sp y)

/-- Assign generic cuts to all part scripts to test the window properties. -/
structure Assigns (W : Wire K ℤ S d) (t : ℤ) (F : Palette l) (g : Grid e I)
    (a : g.Col) (r : Rig A I F.Part) (u : Script A I F.Part → S.pred Mat.one) : Prop where
  mono : Monotone u
  size : ∀ x, d * S.len (u x) = r.mass x
  scalar : ∀ x, u (white x) = W.scalar (.single t (blank g a x))
  part : ∀ i b h, u (dot i b h) = W.X t (g.arc a i) (F.patch b) (age h)

/-- Calibration data for each arc column. -/
structure Calibration (A : Amp) (F : Palette l) (g : Grid e I) (long : ℝ) where
  r : g.Col → Rig A I F.Part
  width : ∀ a, (r a).w = g.w
  ratio : ∀ a, (r a).R = Real.exp g.w
  weights : ∀ a b, (r a).p b = (haarProb K).real (F.patch b).set
  duration : ∀ a, (r a).long ≤ long
  gamma : ∀ a i j, (r a).γ i j = g.w * contact e i.val j.val (g.sample a).val

/-- Outcome meets every required link via witnesses in closed cell footprints. -/
def Reaches (J : Links C) (F : Palette l) (o : I → F.Part) : Prop :=
  ∀ (i k : I) (j : ℕ+), k.val = i.val + j → ∃ p ∈ J.edge j,
    p.1 ∈ closure (F.cell (o i)) ∧ p.2 ∈ closure (F.cell (o k))

/-- Reading hypotheses on a wire on a particular grid with calibration. -/
structure Lit (W : Wire K ℤ S d) (t : ℤ) (V : ℝ → S.Window)
    (J : Links C) {F : Palette l} {g : Grid e I} {long : ℝ}
    (r : Calibration A F g long) : Prop where
  allows : ∀ a i (h : Level A), W.allows t (g.arc a i) (age h)
  sep : ∀ H, long ≤ H → ∀ s s', Disjoint s s' →
    overlap (V H) (cover W t A g s) (cover W t A g s') = 0
  reading : ∀ a u, Assigns W t F g a (r.r a) u → ∃ P, ReadsArc (r.r a) P ∧
    (∀ H, 0 ≤ H → ∀ x y, rk (P.s H x ⊓ P.s H y) = d * overlap (V H) (u x) (u y)) ∧
    (∀ o, P.frame 1 o ≠ ⊥ → Reaches J F o)

/-- Readability with arbitrarily fine grids. -/
def Readable (W : Wire K ℤ S d) (t : ℤ) (V : ℝ → S.Window) (l : Label K C)
    (J : Links C) (e A : Amp) (I : Finset ℤ) (long : ℝ) : Prop :=
  ∀ (F : Palette l) (ε : ℝ), 0 < ε →
    ∃ (g : Grid e I) (r : Calibration A F g long), g.w < ε ∧ Lit W t V J r

/-- **Input hypotheses of the Cell theorem**, on top of the ordinary
P1 stabilization input. Windows only used for nonnegative durations. -/
structure Carousel {M : WordKit} (B : Input K ℤ M) (l : Label K C) (D : Ports C) where
  window : ℤ → D.Place → ℝ → M.Window
  scale : ∀ t v H, 0 ≤ H → (window t v H).scale = H
  pays : ∀ t (s : Finset D.Place) (H : s → ℝ), (∀ v, 0 ≤ H v) →
    (B.gauge t).Pays (fun v : s => D.wt v) (fun v => window t v (H v))
  reads : ∀ v A I n, 1 < I.card → 2 ≤ n → capacity (D.e v) A I < stationSize n →
    ∃ long ≥ 0, ∀ t, Readable (B.wire n) t (fun H => window t v H (stationWord n))
      l (D.links v) (D.e v) A I long

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
