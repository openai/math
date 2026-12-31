module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk.Famous
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Shield
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Row
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-! Aura via ship control. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open LongBridge

namespace Grant

variable {offers : e.O.Sale → Prop} (G : Grant Q paint offers)
variable {x : Qty} {b : Batch M.N} (aud : Audience r x b)
include G aud

/-- Posting at the matched auditorium, for any valid receipt. -/
private lemma seats {u : Receipts M b} (hu : Receipts.Valid r.U u) :
    Posts (pick r L x b).icon (entry r u) := by
  have f := (G.bank.wind.swap.picked aud).2.2
  exact ⟨f.1, fun P h => f.2 P (h x) u hu⟩

variable [PrintingKit]
variable (d : Bool) {f} (hf : e.P.O.Valid f)
include hf

private lemma live : (chest Q d f x b).Live := by
  obtain ⟨_, _, y⟩ := (G.bank.wind.swap.picked aud).1
  have z := G.bank.fly y
  have hu := (aud.1.of_zero G.bank.wind.pad).forms G.aboard.wealth
  exact ⟨G.bank.built z d hf, G.bank.trunk G.funded.stable z d hf (G.seats aud hu)⟩

private lemma call :
    ∃ H ≥ 0, ∀ j : ℚ, 0 < j → ∀ᶠ n in atTop, ∀ K (u : Receipts M b), Receipts.Valid r.U u →
      let v := deadlines Q d f n K j
      let hi := v.cutAt r.U u false
      let lo := v.cutAt r.U u true
      lo ≤ hi ∧ (chest Q d f x b).cabin.Horn (clock e) j K n H hi lo := by
  obtain ⟨_, _, y⟩ := (G.bank.wind.swap.picked aud).1
  obtain ⟨H, hn, h⟩ := G.bank.plume G.funded.stable (G.bank.fly y) d hf
  exact ⟨H, hn, fun j hj => (h j hj).mono fun _ z K _ hu => z K (G.seats aud hu)⟩

omit aud hf

/-- The Aura conclusion, with the pressure game reduced to
(1) economic data as in Grant;
(2) LongBridge's generic paid shield transfer;
(3) the single cube-step contract Raft.
-/
theorem beam [LengthComplete (window Q).dial.D] [LongBridge.Shield]
    (raft : Raft Q paint) : Aura Q paint where
  billed y p _ _ _ fund := G.billed raft y p fund
  live aud d _ hf := G.live aud d hf
  horn aud d _ hf := by
    obtain ⟨H, hn, h⟩ := G.call aud d hf
    exact ⟨H, hn, fun j hj => (h j hj).mono fun _ z _ _ hu => (z _ _ hu).2⟩
  charged aud d f j fund T := by
    have live := G.live aud d fund.valid
    have jp : 0 < j := by exact_mod_cast (fund.broad G.bank.basic.eagle G.hue).pos
    obtain ⟨H, hn, h⟩ := G.call aud d fund.valid
    obtain ⟨⟨_, _, y⟩, p, _⟩ := G.bank.wind.swap.picked aud
    obtain ⟨w, ok, v, _⟩ := G.billed raft y p fund
    exact ⟨⟨live, live.toBuilt, w, ok, v⟩, H, hn,
      (T.season.eventually (h j jp)).mono (fun _ z _ => z _)⟩

end Grant
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
