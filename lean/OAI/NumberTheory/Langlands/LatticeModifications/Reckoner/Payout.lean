module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Statement
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Original
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Physical
import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Tailor
import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Null
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Spending
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open scoped Ac WindowOp
open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Dust

set_option autoImplicit false

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {d : Podium B} (t : Issuer d) (b : d.R.Back)
variable {g : Foundry B S} (s : g.Shop) (r : (B.script S t.sys).Record)

local notation "J" => d.speaker b
local notation "χ" => s.chart t.tailor r

attribute [local instance] Podium.minusQ

theorem cashed (key : t.tailor.Key s) (sound : r.Sound) :
    Cashed t b s r := by
  have valid : (χ).Valid r.tray.badges := key.shiny.valid r sound
  have q := valid.quotient
  have n {ι : Type} [Fintype ι] (A : ι → Badges) (H) (hs : ∀ i, A i ⊆ r.tray.badges) :=
    cash_ker t b ((χ).terms H A).down (g.nulls t.sys r H A)
      (fun v => Guilloche.nulls key v r H A sound hs)
  have ink (c : Cell Badge) (hc : c.Fits r.tray.badges) :=
    cash_ker t b ((χ).cob c) (g.ink t.sys r c)
      (fun v => key.mark v r c sound hc)
  refine ⟨valid, cashPairs t b, ?_, ?_, ?_⟩
  · intro ι _ A H w hs
    refine ⟨?_, n A H hs w⟩
    exact ((J).map_seq ..).symm.trans ((congrArg _ (q.terms hs H)).trans ((J).map_aid _))
  · intro c w hc
    exact (receipt ((J).toAF.seq (win w)) _ _ _ (valid.signed.split hc)).trans (ink c hc w)
  · intro c hc
    exact spend_mapped t b _ _ _ ((g.mill r.tray).cell c).d _ ((χ).col c).down
      ((χ).col c).up ((χ).row c).down (valid.signed.split hc) (valid.signed.complex hc)
      (q.col hc.sub) (q.test hc)
      (n (fun i : Pair c.G => c.A ∪ i.j) c.G (fun i => Finset.union_subset hc.sub
        (Finset.mem_powerset.mp (hc.grains i.mates.mem))))
      (ink c hc)

theorem paidOut (ready : g.Ready) (key : t.tailor.Key s) (sound : r.Sound) :
    PaidOut t b s r := by
  have w := TokensMS.partialRecipe ready.on key.shiny.toReady (⟨1, one_pos⟩ : Place.Size) sound
  exact physical t b s r (cashed t b s r key sound) w.light w.fresh

variable [VelocityKit.{0}]
variable {p : Nat.Primes} {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}

/-- Direct FS specialization at the F Issuer. -/
theorem revenuePaid (h : m.Warranty s l H) (r : (m.script S).Record)
    (sound : r.Sound) :
    let issuer := m.issuer h.polished
    let back := h.polished.back
    let ledger := Chart.map (s.chart issuer.tailor r) (m.toPodium.speaker back)
    PaidOut issuer back s r ∧ ledger.book = revenue h r := by
  have hp := paidOut (m.issuer h.polished) h.polished.back s r h.ready (h.charter.key _) sound
  exact ⟨hp,hp.accounts.book⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
