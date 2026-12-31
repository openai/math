module

public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.RankMono.TightGrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Specializing tight restrictions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

variable {v : R.Place} {s : Specialization v} {x y : ℝ} {A : R.Bundle}

/-- Compatibility of a sum with specialization on one window. -/
def OnSup (s : Specialization v) (x y : ℝ) (A : R.Bundle) (X D : A.Cut) : Prop :=
  s.sp x y A X ⊔ s.sp x y A D = s.sp x y A (X ⊔ D)

namespace OnSup
attribute [local instance] RankMetric.topologicalLattice

variable [s.Good] {X D : A.Cut}

theorem sat (hx : A.Rational X) (hd : A.Rational D)
    (e : A.sat X ⊔ A.sat D = A.sat (X ⊔ D)) : OnSup s x y A X D := by
  rw [OnSup, s.sp_of_sat _ _ hx, s.sp_of_sat _ _ hd, s.sp_of_sat _ _ (hx.sup hd),
    ← (v.reduce_rightExact x y).sub_sup, e]

theorem le (h : D ≤ X) : OnSup s x y A X D := by
  rw [OnSup, sup_eq_left.mpr h, sup_eq_left.mpr (s.sp_mono _ _ _ h)]

theorem limit {X' D' : ℕ → A.Cut} (hx : Tendsto X' atTop (𝓝 X))
    (hd : Tendsto D' atTop (𝓝 D)) (h : ∀ n, OnSup s x y A (X' n) (D' n)) :
    OnSup s x y A X D := by
  have c := s.continuous_sp x y A
  exact tendsto_nhds_unique_of_eventuallyEq
    ((c.continuousAt.tendsto.comp hx).sup_nhds (c.continuousAt.tendsto.comp hd))
    (c.continuousAt.tendsto.comp (hx.sup_nhds hd))
    (Eventually.of_forall h)

theorem grade {E : A.Cut} (hd : OnSup s x y A X D) (he : OnSup s x y A X E)
    (h : D ≤ E) :
    grCut (s.sp x y A D) (s.sp x y A E) (s.sp x y A X) =
      s.sp x y A (grCut D E X) :=
  (s.spMono x y A).grCut_of_sup h hd he

end OnSup

variable {w : ℝ}

theorem Port.continuous_D (h : Continuous (port.F l w)) (C : R.Bundle) :
    Continuous (fun a => port.D l w a C) := by
  have c : LipschitzWith ⟨len R.G C.gen, (len R.G).nonneg _⟩
      ((tLeft C.gen).sub (X := (port.S t w).gen)) :=
    LipschitzWith.of_dist_le_mul fun _ _ => by
      rw [Sb.dist_eq, Sb.dist_eq]
      exact ((tLeft_scales C.gen).sbDist_mul ..).le
  exact c.continuous.comp h

theorem OnSup.dense [s.Good] [Ambient R] [T2Space G] [SecondCountableTopology G]
    (ht : t.Valid) (hl : l.Valid) (hs : l.Separation)
    {C : R.Bundle} {f : Profile G} {g : ℕ → Profile G}
    {X : (C.tensor (port.S t w)).Cut} {j : ℕ → (C.tensor (port.S t w)).Cut}
    (hc : Continuous (port.F l w)) (hg : Tendsto g atTop (𝓝 f))
    (hr : ∀ n, l.Regular (g n)) (hj : Tendsto j atTop (𝓝 X))
    (tight : ∀ n b, b ≤ g n → l.Regular b →
      OnSup s x y (C.tensor (port.S t w)) (j n) (port.D l w b C))
    {a} (ha : a ≤ f) :
    OnSup s x y (C.tensor (port.S t w)) X (port.D l w a C) := by
  obtain ⟨b,r,hb⟩ := mem_closure_iff_seq_limit.mp (hs.dense_regular ht hl a)
  have z := hb.inf_nhds hg
  rw [inf_eq_left.mpr ha] at z
  exact limit hj ((Port.continuous_D hc C).continuousAt.tendsto.comp z)
    (fun n => tight n _ inf_le_right ((r n).1.inf hl ht (hr n)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
