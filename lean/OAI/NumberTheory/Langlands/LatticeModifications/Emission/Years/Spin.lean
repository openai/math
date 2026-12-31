module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShrinkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Literal

/-!
# Reduction to spins
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I}
variable (x : Years K S) (U : UFrame I) (a b : x.Layouts)
  (p : x.Buttons) (s : ℕ → ℕ) (c : Seal.Mode) (F : Face) (m : S.Records)
  (ν : ∀ i, (x i).bench.S.Move)

/-- Motion taking the seed region to inside itself. -/
def Spins : Prop :=
  ∀ᶠ i in U.f, (x i).bench.S.act (ν i) (x i).regionSeed ≤ (x i).regionSeed

variable {x U a b p s F m ν}

theorem Spins.twirls (h : x.Spins U ν) (F : Face) (m : S.Records) :
    let B := (x.stage U).hedge m F
    B.Twirls B ν :=
  ⟨fun g => g, fun g => ⟨g.width,
    (g.supports.and h).mono (fun i p => (p.1.move (ν i)).mono p.2),
    .of_forall fun _ => trivial⟩⟩

abbrev Spins.spin (h : x.Spins U ν) (F : Face) (m : S.Records) :
    (x.scene U F m).seed.Map (x.scene U F m).seed :=
  (h.twirls F m).seeds F.plainHead.eff

/-- Spins act preserving isotypes. -/
def HasDrift (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records) :=
  ∀ ν (h : x.Spins U ν), Nonempty ((x.scene U F m).Drift c (h.spin F m))

namespace Shrinks

variable (h : x.Shrinks U a b p s F m ν)
include h

omit [Serre.Available] in
theorem spins : (x.resize b).Spins U ν :=
  (h.fits.and h.region).mono fun _ p => p.1.trans p.2

theorem seeds_comp :
    (h.twirls.seeds F.plainHead.eff).comp
        ((h.toGrowth.includes F m).seeds F.plainHead.eff) =
      h.spins.spin F m := by
  unfold Hedge.Twirls.seeds Hedge.Includes.seeds
  rw [Graph.Map.box_comp, Hedge.Includes.graph_literal]
  rfl

theorem of_drift [SealLaw] [DayLaw] [EnlargeLaw] {c : Seal.Mode}
    (d : (x.resize b).HasDrift U c F m) : h.Valid c := by
  have w := d ν h.spins
  rw [← h.seeds_comp] at w
  obtain ⟨_,ha⟩ := h.small
  obtain ⟨_,hb⟩ := h.large
  have A := ha.lights c
  have B := hb.lights c
  obtain ⟨p,t⟩ := Scene.Drift.points A.ready B.ready w.some
    A.staffed.bench B.staffed.bench (h.enlarges.points c)
  constructor <;> unfold shrink <;> rw [shrinkRep_eq _ _ _ _ _ _ _ _ h.twirls]
  · exact p
  · exact t

end Shrinks

end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
