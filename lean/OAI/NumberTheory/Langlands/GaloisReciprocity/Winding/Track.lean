module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Shield

/-!
# Sample geometry for two-strip transmission

Two checkpoints (a shallow and a deeper set of samples), and exit samples.
Bottom and top are predicates on arbitrary samples. Low propagation to
shallow checkpoint from bottom and deep checkpoint; high propagation to
deep checkpoint and exit from shallow checkpoint and top.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

/-- Depths, active and passive points. Passive shortened through L × total depth. -/
structure Sample (G X Y : Type*) where
  depths : G → ℝ
  x : X
  y : Y

variable {G : Type*} [Fintype G]
variable {X : Type*} [Lattice X] [Ranked X] [BT X]
         {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
         {Z : Type*} [Lattice Z] [Ranked Z] [BT Z]

/-- Passive endpoint family interpolates shorter. -/
def Earlier [MetricSpace Y] (p : Y) (m : ℝ → Y) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → interp p (m t) (s/t) = m s

namespace Sample

def span (s : Sample G X Y) := ∑ j, s.depths j

structure Good (o : X) (s : Sample G X Y) : Prop where
  nonneg : 0 ≤ s.depths
  pos : 0 < s.span
  below : s.x ≤ o

structure Top (r : G → ℝ → X) (m : G → ℝ → Y)
    (L τ : ℝ) (s : Sample G X Y) : Prop where
  nonneg : 0 ≤ s.depths
  marker : ∃ j, 0 < s.depths j ∧ s.span - s.depths j ≤ τ ∧
    s.x ≤ r j (s.depths j) ∧ s.y = m j (L*s.span)

def light (P : BT.Product X Y Z) (p : Y) (L : ℝ)
    (b : G → ℝ → ℝ) (s : Sample G X Y) :=
  P.mul s.x (pulse p s.y (L*s.span) (receipt b s.depths))

end Sample

/-- Propagate an affine upper bound. -/
def Pathway (P : BT.Product X Y Z) (p : Y) (L A : ℝ)
    (src dst : Set (Sample G X Y)) : Prop :=
  ∀ ⦃b⦄, Funds L A b → ∀ z c d,
    (∀ s ∈ src, Sample.light P p L b s ≤ shift z (c+d*s.span)) →
    (∀ s ∈ dst, Sample.light P p L b s ≤ shift z (c+d*s.span))

/-- Geometry for one pair of bottom / top tolerances. -/
def Track (P : BT.Product X Y Z) (o : X) (p : Y)
    (r : G → ℝ → X) (m : G → ℝ → Y) (L A : ℝ)
    (i : G) (δ : G → ℝ) (probes : Set X)
    (τ W bot roof : ℝ) : Prop :=
  ∃ (H : ℝ) (U V exit : Set (Sample G X Y)) (u v : ℝ),
    0 < H ∧ 0 < u ∧ u < v ∧
    (∀ s ∈ U, Sample.Good o s ∧ s.span ≤ u) ∧
    (∀ s ∈ V, v ≤ s.span) ∧
    Pathway P p L A ({s | Sample.Good o s ∧ s.span ≤ bot} ∪ V) U ∧
    Pathway P p L A (U ∪ {s | Sample.Top r m L τ s ∧ s.span ∈ Set.Icc roof H}) (V ∪ exit) ∧
    (∀ x ∈ probes, ∃ s ∈ exit, δ ≤ s.depths ∧ s.span ≤ W ∧
      x ≤ s.x ∧ s.y = m i (L*s.span))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
