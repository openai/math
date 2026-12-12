module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.KummerGraph
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TaylorSeparation

/-!
# KummerArc

Stronger backing for *Arithmetic estimates* L19601–2. Even realizing our log ratios
on algebraic arcs in a family of Kummer extensions, and getting
our graph flags from precisely these arcs.
As KummerGraph and GraphsProof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

namespace KummerArc

open KummerGraph Groups GeometricFamilies OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer
open Filter
open scoped _root_.Topology

/-- A family as in KummerGraph, together with a seeded chart and
map into a central system. -/
structure Stage (K : IntermediateField ℚ ℂ) where
  H : Hall
  y : H.Aˣ
  z : C(H.Mark, ℂ)
  M : Panel 2 H (Fin 2)
  sep : IsUnit ((y : H.A) - 1)
  src : Source (Global.pair y)
  pre : M.Presented
  rings : ∃ m d, KummerRealization y z M m d
  log (s) : PeriodLemmas.Kummer.Log (H.seat (H.loc s)) y (z s)
  ext : Extension M

  D : Desk K
  J : Hall
  A : Hall
  f : Hom J A
  B : Patch Unit f
  g : Pass D J
  i : Pass J H
  coord : i.ψ y = B.coord ()

  r : ℚ
  tune : z (i.lift (g.lift D.zero)) = r * tatePeriod

  seed : (M.pull i).Seeded
  center : ((M.pull i).pull g).Presented

  Y : Slot 2 K PairIx
  N : Matrix (Fin 2) PairIx K
  inc : Y.Map ⟨D,_,center⟩ N
  mono : Function.Injective N.mulVec

variable {K : IntermediateField ℚ ℂ} (s : Stage K)

/-- A series for the log difference on a polynomial displacement arc;
the resulting flag is its graph upon pulling along our inclusion. -/
def Part (t : K⟦X⟧) : Prop :=
  ∃ a F, Starts a ∧ s.B.HasArcFlag s.g (s.M.pull s.i) a F ∧
    F.comap (castL s.N) = ModuleFlag.graph t ∧
    ∀ v : ℂ → s.J.Mark, v 0 = s.g.lift s.D.zero →
      ContinuousAt v 0 →
      (∀ᶠ w in 𝓝 (0 : ℂ),
        v w ∈ s.B.fiber (s.g.lift s.D.zero) ∧
        s.B.diff (s.g.lift s.D.zero) (v w) = travel a w) →
      let L := fun w => s.z (s.i.lift (v w)) - s.z (s.i.lift (v 0))
      AnalyticAt ℂ L 0 ∧
        taylorSeries 0 L = PowerSeries.map (algebraMap K ℂ) t

/-- Ratio construction after two graph flags. -/
def Recipe (Y V : Slot 2 K PairIx) (d a : K⟦X⟧) : Prop :=
  ∃ (P : Slot 2 K (PairIx ⊕ PairIx)), Y.IsSum Y P ∧
    ∃ (Q : Slot 2 K (Unit ⊕ PairIx)), ∃ j q,
      Q.Map P j ∧ Q.Map V q ∧ Function.Injective j.mulVec ∧ Function.Surjective q.mulVec ∧
      (((ModuleFlag.graph d).plus (ModuleFlag.graph (a * d))).comap (castL j)).map (castL q) = ModuleFlag.graph a

def Shows (liberal : Bool) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (S : Set K⟦X⟧), GraphSet liberal S ∧ FromLogRatios S ∧
    ∃ (U : Slot 2 K Unit) (V : Slot 2 K PairIx),
      U.IsUnit ∧ U.IsSum U V ∧
      ∃ (s : KummerArc.Stage K) (d : K⟦X⟧), d ≠ 0 ∧ KummerArc.Part s d ∧
        ∀ a ∈ S, KummerArc.Part s (a * d) ∧ KummerArc.Recipe s.Y V d a

end KummerArc

class KummerArc : Prop where
  show_parts : ∀ (liberal : Bool) (K : IntermediateField ℚ ℂ) [IsAlgClosed K],
    Algebra.trdeg ℚ K < Cardinal.aleph0 → KummerArc.Shows liberal K

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
