module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerBurst
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Verify

/-!
# Paying through annual dawn
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open Forge Supply Filter

theorem slipway {I D ι : Type} [AddCommGroup D] {M : Machine I} [BurstLaw]
    {e : Edict M D ι} (basic : e.Basic)
    (breaks : ∃ l, Daybreak e.st.U e.st.K e.st.F l) :
    e.Slipway := by
  intro p θ backs stocks early r b roles _ A spare x normal
  let good (l : Launch M D) : Prop :=
    ∃ q, l = ⟨p.n+1, θ 1, q⟩ ∧
      ∃ E k, Tendsto k e.st.U.f atTop ∧ p.Slice e.st E k θ 1 q
  have h : p.Burst θ e good := by
    refine ⟨backs.axis,early,fun _ => breaks,fun E reserve => Slow.affordable ?_⟩
    apply ((stocks _ reserve).and (backs.licenses reserve)).mono
    rintro k t ⟨a,g⟩
    exact ⟨a,fun q slice => ⟨g _ one_pos q slice,q,rfl,E,k,t,slice⟩⟩
  obtain ⟨q,ok,away,before,q',eq,u⟩ := BurstLaw.launch h basic r b roles A spare x normal
  cases eq
  exact ⟨q,ok,away,before,u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Wall Supply Filter

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {w : Wharf M} {Q : Counter S w.st.F}
    (day : ∃ l, Daybreak w.st.U w.st.K w.st.F l)

namespace Shell

variable [OpenWater] [HarborCore] [Forge.BurstLaw] {D : Shell w Q} (h : D.Honest)

include h day

theorem Honest.keystone :
    Keystone D.edict D.office :=
  h.keystone_of_rise (h.rise (Edict.slipway h.basic day))

end Shell

namespace Deposit

variable {v : Viewer M} {D : Deposit w.st v Q} (h : D.Window w)
variable [Serre.Available.{0}]
  [OpenWater] [HarborCore] [Forge.BurstLaw] [BillingLaw] [KeystoneLaw]

include h day

theorem Window.full :
    Q.FullBond (D.edict w) Q.bill where
  toBond := h.honest.bond
  squares d u := (apart_iff ..).mpr u
  cure d z p := by
    have keystone : Keystone (D.edict w) D.office := h.honest.keystone day
    have kept := KeystoneLaw.kept keystone
    refine ⟨(fun r => r = D.office.reader (D.edict w).st.U), ?_, Q.accord.eff d, ?_⟩
    · have ready := kept.ready
      have sound := ready.sound
      -- Both certificates are available.
      assumption
    intro t pos r b roles zone A a x hx
    obtain ⟨l,ok,apart,before,u,g⟩ :=
      h.late (Edict.slipway keystone.basic day) d z p t pos r b roles zone A a x hx
    refine ⟨l,ok,apart,before,u, g.mono ?_⟩
    intro y late
    rintro _ rfl
    exact h.honest.writes.laws.late h.aboard.pad keystone.basic.heading ⟨_,_,ok⟩ late

end Deposit

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
