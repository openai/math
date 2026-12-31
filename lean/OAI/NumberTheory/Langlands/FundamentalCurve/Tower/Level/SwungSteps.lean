module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Swung
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToothRack.Tooth
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveChime.PairingChime
public import OAI.NumberTheory.Langlands.FundamentalCurve.DisplacementAPI
import OAI.NumberTheory.Langlands.JetInfo
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade

/-! Sweeps and renewal. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology
open scoped CompactlySupported

open ED

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}


private theorem tip_thin {g} (tip : l.Tip g 1) {U : Set (lie q).Z} (hU : U ∈ 𝓝 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ w, ((lie q).slotSweep l w 0 (g n)).Thin U δ := by
  obtain ⟨V,hV,c,sub⟩ := exists_mem_nhds_isClosed_subset hU
  filter_upwards [tip.support V hV, tip.thin δ hd] with n s t w
  change tsupport (g n - 0 : Profile q.G) ⊆ U ∧ ∀ z, (g n - 0) z ≤ δ
  rw [tsub_zero]
  exact ⟨(closure_minimal s c).trans sub, fun z => (t z).le⟩

theorem swung_steps [HaveChime] [SetupPricesAPI] [(lie q).CompactLaws] [(lie q).ToothRack]
    (h : l.RunSetup (T.motion q)) (tape : (lie q).IsTape l)
    {a : Scalar B.R} (hs : a.Valid) (ec : ∃ Λ, B.R.EC Λ)
    (d : (lie q).Displacement (lie q).slotSweeps) :
    Swung q l := by
  intro s p hp g tip ε he
  obtain ⟨u,lo,hi,ha,hb,env,U,hU,δ,hd,comp⟩ := ToothRack.ready hp d.guards he
  obtain ⟨X,Y,hX,hY,sX,sY,grab⟩ := HaveChime.renew h hs ec u ha hb lo hi
  filter_upwards [tip_thin tip hU hd] with n thin w
  refine ⟨X,Y,hX,hY,sX,sY,?_⟩
  obtain ⟨v,eX,eY,vl,vh⟩ := grab w (g n) (tip.ok n) (by
    filter_upwards [comp] with i hcomp W w'
    have ok : l.slots.GOK w' 0 (g n) :=
      h.prices.slots.valid.gzero ((tip.ok n).any_width w')
    exact hcomp _ (tape.slotSweep_mem ok) (thin w') W)
  exact ⟨v,eX,eY,env v vl vh⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
