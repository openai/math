module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.River
import OAI.NumberTheory.Langlands.Serre.AbelBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bidder
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stairwell

/-!
# Peak recoil: issue embossed fees

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology
open scoped Ac

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

namespace Envelope

variable (P)

/-- Annual lamp. -/
@[instance_reducible] def ray (y : v.Years) (i : v.turret.M y.1) : Lamp (v.machine.bench y) :=
  { P.spectrum.lamp y with
    factor := (P.spectrum.lamp y).factor / P.area y.1 i
    pos := div_pos (P.spectrum.lamp y).pos (P.pos _ _)
  }

variable {P}

section
variable {C : Bench} (p : Lamp C) (f : C.S.Region) {Y : C.N} (U : p.Cut Y)

private def win (z : TokenBid Y) :=
  Shallow p U 0 z ∧ C.s.Supports f z.coin

private def candidate : TokenBid Y :=
  letI : Nonempty (TokenBid Y) := ⟨⟨⟨Y,0⟩,0⟩⟩
  Classical.epsilon (win p f U)

private theorem gets (h : Furnished p) (b : C.S.Bank f) (u : p.Free U) :
    win p f U (candidate p f U) := by
  obtain ⟨z,⟨e,t,_,s⟩,l,_⟩ := bid h b u le_rfl (drawer_of_free b u)
  let : Nonempty (TokenBid Y) := ⟨z⟩
  refine Classical.epsilon_spec (p:=win p f U) ⟨z,⟨e,t,?_⟩,s⟩
  rw [l]
  refine le_of_eq (p.film.isZero (X:=U.defect U) ?_)
  unfold Sb.defect
  have t : U.incl ≫ₐ U.proj = 0 ↔ IsZeroA (U.incl ≫ₐ U.proj).range.obj :=
    Serre.map_eq_zero (.id _) _
  rw [← Mor.le_ker_iff, Sb.ker_proj, Mor.range_seq, Sb.range_incl] at t
  exact t.mp le_rfl
end

private def send (P : v.Envelope L) (f : Region v.machine) (b : v.FareTag) (y) (X) (i : v.turret.M y.1) :
    Bid v.machine y (f y) X :=
  candidate (P.ray y i) (f y) (P.spectrum.chart y i b.yaw false _)

variable [HarborCore]
variable {b : v.FareTag} {m : v.Years → Marker}

/-- Stamp any word meeting the marker condition, using only a year-local procedure. Cost
all zero against zero budget (pay at a free price). -/
private theorem stamped (veh : a.Vehicle) (h : P.Current m b (fun _ _ => 0))
    (z : b.width = 0)
    (r : Region v.machine) (u : ThinZone v.st.U r) :
    P.edict.Emboss m r b := by
  let f := fun y => P.edict.region y \ r y
  let S := P.send f b
  have bank : BankZone v.st.U f :=
    (Filter.Eventually.and veh.bond.basic.bank u).mono fun _ e => e.1.sdiff e.2
  refine ⟨fun y X i => slipCoin (S y X i), ?_⟩
  intro Y t ink g eq
  have p : P.Copy m b Y := ⟨z,t,ink⟩
  obtain ⟨auth,s⟩ := p.ticket veh bank
  let R := v.root f Y
  have hit (k : v.Pick) : ∀ᶠ y in v.st.U.f,
      win (P.lamp k y) (f y) ((P.office k).duo.hi b.yaw y (R y))
        (S y (Y y) (k y.1)) :=
    ((h.free k (p.root auth)).and bank).mono fun y e =>
      gets _ _ _ (veh.furnished k y) e.2 e.1
  have pay : Pulse.IssuedAt g v.st.U f := by
    refine (v.turret.split v.wheel.U).mpr ?_
    intro k
    filter_upwards [eq,s,hit k] with y ey sy hy
    let c := (v.machine.bench y).s
    rw [ey]
    have a : c.Supports (f y) (v.lock f Y y).fee := sy
    exact hy.2.seq ((c.supports_passive ..).seq ((a.wl _).seq (c.supports_passive ..)))
  refine ⟨h.switch veh p auth g (pay.uses.mono (.of_forall fun _ => sdiff_le)) ?_,
    pay.uses.mono (.of_forall fun _ => by simp [f,sdiff_eq])⟩
  intro k
  refine ⟨fun y => S y (Y y) (k y.1), (hit k).mono fun _ e => e.1, eq.mono ?_⟩
  intro y ey
  rw [ey]
  rfl

/-- Take common precursor for the two equal labels, arranging diagonals enabling issuance.
-/
theorem partners {d : v.Dew} (flows : P.Flows d) (veh : a.Vehicle) :
    P.edict.Partners True := by
  intro A ua r ur t t' xt xt' e
  obtain ⟨s,rs⟩ := veh.bond.basic.stair ua
  let m := s.stamp.mark
  have twin : Dew.Twin v t t := ⟨xt.supports, xt, rfl⟩
  have twin' : Dew.Twin v t t' := ⟨xt.supports,xt',e⟩
  have get := flows m (fun _ _ _ => 0) (.of_forall fun _ _ => by
    simp only [zero_div]; exact tendsto_const_nhds)
  obtain ⟨k,l,c,h,h'⟩ := (v.turret.long.and
    ((d.cash_thaw rs xt.supports).and ((get _ _ twin).and (get _ _ twin')))).exists
  exact ⟨s.sample (d.thaw t l),rs.trial _ (c l),rs.start _ (c l),
    fun _ => d.annul twin l, stamped veh (h l) (d.collapse twin l) r ur,
    stamped veh (h' l) (d.collapse twin' l) r ur⟩

end Envelope
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
