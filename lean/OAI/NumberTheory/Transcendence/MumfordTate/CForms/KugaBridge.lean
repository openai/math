module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaClass
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorOutput
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Class
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Natural
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Trace
import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMat
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub

/-!
# Parametric bridge

Combine the G results, Hodge/analytic readiness, detector output,
and Eichler transport to prove the Kuga–Sato assertions and
supply the packet periods for the group argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

open Detector Groups MixedTate.Elliptic MixedTate.Modular.Weight
open Matrix Filter

variable {n M : ℕ} {T : KSModel M}

namespace Space

variable (S : Space T n) {ι : Type} [DecidableEq ι] [Fintype ι]
  (r : S.Frames ι) (R : Rule)

/-- Conditions from Hodge theory and forms comparison. -/
structure Setup : Prop where
  pureWeight : (R.obj r).PureWeight RI.hod (middle n)
  reality : S.Reality r R
  kernel (v) : S.Tall r R v → S.openB r v = 0 → v = 0
  extracts : ∃ e : S.Extractor, Nonempty (S.Reader r R e) ∧ Nonempty (S.TestData e)

end Space

def Ready (R : Rule) : Prop :=
  ∀ {n M : ℕ} {T : KSModel M} (S : Space T n)
    {ι : Type} [DecidableEq ι] [Fintype ι] (r : S.Frames ι), S.Setup r R

/-- Assembly node for Kuga–Sato and packet conclusions. -/
def Bridge : Prop :=
  ∀ (geo : GeoPred) (t : Sys ⊥ Unit) (φ : Phi) (R : Rule),
    G.Numerical geo t φ →
    ComparisonAll geo →
    FrobeniusClassesAll geo φ →
    R.Geometric ≤ geo ⊥ →
    R.Natural →
    Ready R →
    DetectorOutput R φ →
    KS geo R ∧ Packets geo ∧ Realizations geo R

namespace Space

open Cell

variable {S : Space T n} {ι : Type} [DecidableEq ι] [Fintype ι]
  {r : S.Frames ι} {R : Rule} {φ : Phi}

private lemma reading {e : S.Extractor} (d : S.TestData e)
    (hd : DetectorOutput R φ) (A : Packet (R.obj r) n M)
    (hA : ∀ f : Newform n, f.level ∣ M → d.Accepts r (A.hol f) f.a) :
    A.Reading φ := by
  have m : (M : ℂ)^n ≠ 0 := pow_ne_zero _ (by have := T.hM; exact_mod_cast (by omega : M ≠ 0))
  filter_upwards [hd d.B S.X inferInstance inferInstance d.x d.faces r] with p hp i
  obtain ⟨j,hj⟩ := hp i
  refine ⟨j, ?_⟩
  intro f hf t δ v hv
  have ht := hj _ _ t δ (hA f hf) hv
  unfold Test at ht ⊢
  dsimp only at ht ⊢
  rw [map_smul, map_smul, map_smul, smul_comm t, smul_comm δ, ← smul_sub,
    ← smul_add] at ht
  exact (smul_eq_zero.mp ht).resolve_left m

variable [Cell.Frames.Existence] [Cell.HBFinite]

private lemma kernel (hR : R.Natural) :
    (R.obj r).IsSub (LinearMap.ker (S.openB r)) := by
  let f := Cell.singleMap S.j
  obtain ⟨_, ⟨b⟩⟩ := (Cell.single (T.kuga n)).exists_frames (algebraMap ℚ ℂ) (middle n)
  let m := Cell.pullMat (algebraMap ℚ ℂ) f r.b b.b
  have e (v) : S.openB r v = b.B (m *ᵥ v) := by
    rw [openB, LinearMap.comp_apply, Cell.Frames.B_apply, Cell.Frames.B_apply]
    simp only [map_sum, map_smul]
    exact (Cell.Frames.expresses_pull f r b).mulVec v
  have ke : LinearMap.ker (S.openB r) = m.mulVecLin.ker := by
    ext v
    rw [LinearMap.mem_ker, e, ← map_zero b.B, b.bijective_B.1.eq_iff]
    rfl
  rw [ke]
  exact (hR.pull LandsIn.rat f r b).ker

end Space

theorem Bridge.assemblyStep
    [Cell.Frames.Existence] [Cell.HBFinite] [Resolution] [Theory] [KSModels]
    (he : EichlerInput) (b : GroupBridge) :
    Bridge := by
  intro geo t φ R hn hc hf hg hnat hready hd
  suffices ha : Realizations geo R from ⟨ha.ks b, ha.packets, ha⟩
  intro M n T S ι _ _ r
  have hm := hg ι _ _ _ (R.geometric_rat r)
  obtain ⟨hp,hr,hk,e,⟨q⟩,⟨d⟩⟩ := hready S r
  have hs : S.Split r R :=
    ⟨⟨_, _, hn.polarizable _ hm _ hp⟩, Space.kernel hnat, hk⟩
  obtain ⟨A,hA⟩ := S.packet hr hs d q he
  have hu := A.full_of_comparison zClosed_glSubStabilizer resBot_surjective (hc _ hm)
  have ha := Space.reading d hd A (fun f h => (hA f h).2)
  have hfc := hf _ hm
  have hcr := ha.crTraces hu (hn.crPure _ hm _ hp) hfc
  exact ⟨A, hm, (fun f h => (hA f h).1), hu, hcr.etaleTraces hu hfc⟩

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga
