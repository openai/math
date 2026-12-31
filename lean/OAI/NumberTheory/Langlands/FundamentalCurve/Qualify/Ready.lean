module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Production
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Small

/-!
# Joint final reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open SetTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open Cardinal

def Provision : Prop :=
  ∀ (B : Base) [B.Valid] [B.R.NeutralTensor],
    Ambient B.R ∧ SlopeTensor B.R ∧ IsDense B.R ∧ ReadsAll B

variable [GermAPI] [Jet.VisibilityAPI] [Jet.MotionAPI] [Horizon.API]
variable [SpCylAPI] [JetLaw.API] [PNT.PrimeTheorem] [LargeBatteryAPI] [Valise.API]

theorem ready (phase : Jet.PhaseTheorem) (supply : Provision) :
    RealizeAPI ∧ KeeperAPI := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro B _ _ K _ _ _ _ _ _ _ _ D hd L t ht hf hc
    obtain ⟨ambient, slope, dense, read⟩ := supply B
    obtain ⟨P⟩ := production phase read hd ht hf hc
    exact ⟨P.C, P.neutral, P.rank, P.full, P.F, P.ne, P.big, P.valid, P.realize⟩
  · intro B _ _ G _ _ _ _ _ _ D hd L t ht hf hc ι size I w f k
    obtain ⟨ambient, slope, dense, read⟩ := supply B
    obtain ⟨P⟩ := production phase read hd ht hf (hc.symm ▸ univ_mem)
    have := P.ne
    have := P.big
    have realizes := P.realize (ContinuousMonoidHom.id G) Function.surjective_id hd D.comp_id.le
    have keeps : ∀ᶠ l in P.F, ∀ i s,
        (P.C.gen ◁ₐ f i).push (l.cell (I i) (w i) s) ≤ l.cell (I i) (w i) s :=
      Scene.gather size fun i =>
        Scene.gather (SmallIndex.countable _) (P.keep hc (k i))
    obtain ⟨l, ⟨m, hm, ph, le⟩, keep⟩ := (realizes.and keeps).exists
    exact ⟨P.C, P.neutral, P.rank, l, m, hm, ph, le, keep⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
