module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Candle
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ButtonsWind
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

@[expose] public noncomputable section

/-!
# Pressed passive steps in a single mode
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge

open Supply Filter

variable {I : Type} {M : Machine I} {s : Station I} {p : Forge M}
    {E : I → Tokens} {k : I → ℕ} {t : ℚ}
    {α : Type} {Y : α → I → Tokens} {P : Battery M}

/-- Forget press structure to get a mixed tuple of individual
wreaths. Only for a forge with a single mode. -/
lemma Presses.single {f : ∀ j, StepOp (Y j) P} (h : p.Presses s E k t f)
    (g : Tendsto k s.U.f atTop) (ht : 0 < t) (d : ∀ i, p.net.mode i)
    (one : ∀ i m, m = d i) :
    p.Runs s E k d t f := by
  filter_upwards [h, g.eventually (eventually_ge_atTop t.den)] with i hi big
  have pos : 0 < count (k i) t := by
    rw [← Nat.cast_pos (α := ℚ)]
    apply (mul_pos_iff_of_pos_right (mesh_pos (k i))).mp
    exact ((Aligned.den big).floor ht.le).trans_gt ht
  refine hi.runs_each _ (fun _ => pos) (M.bench i).rank_tensor (M.bench i).rank_unit ?_ ?_
  · rintro _ _ _ ⟨_,_,r,_⟩
    exact r
  · rintro _ _ _ _ ⟨m,a⟩ -
    rwa [one i m] at a

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge

/-!
# Harbor approvals and lit candles
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Wall Supply Filter

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {w : Wharf M} {Q : Counter S w.st.F}
variable [OpenWater]

namespace Shell.Honest

variable {D : Shell w Q} (h : D.Honest)
include h

lemma ward :
    Ward w.st D.office.duo Q.ledger.heading (fleet.provider w.st M) :=
  h.aboard.sail.ward _ _ h.ledger.heading h.regular.toRates h.regular.stretch

variable [HarborCore]

lemma harbor : Harbor w.st D.office Q.ledger.heading :=
  HarborCore.harbor h.ward h.ledger.heading

lemma reckons : Reckons w.st D.office.lamp :=
  HarborCore.reckon h.aboard.sail.anchor

lemma licensed : D.teller.schedule.Licensed w.st Q.ledger.heading D.office :=
  fun fee _ _ f s p => h.harbor.runs f s (h.paid fee f s p)

theorem approves :
    D.office.Approves w.st w.st.Open Q.ledger.heading D.edict.toOrders := by
  have b : Orders.LE _ _ :=
    h.aboard.sail.basisApproval D.office rfl _ h.ledger.heading h.regular
  have s := h.harbor.schedule _ h.licensed
  constructor
  · intro _ fee q m
    rcases (motion_iff ..).mp m with k|k|k
    · exact b.motion fee q k
    · exact s.motion fee q k
    · cases k with
      | ray a d q z u g =>
        exact (h.harbor.emits _ _ _ (h.scalar u)).pulse q g
  · intro x p f _ m
    rcases (shot_iff ..).mp m with k|k
    · exact b.fired x p f k
    cases k with
    | block _ _ u => exact (h.harbor.emits _ _ _ (h.scalar u)).kill rfl
  · intro _ d u
    exact h.separates d ((apart_iff ..).mp u)

lemma writes : HarborWrites D.edict D.office :=
  HarborCore.write h.ward h.basic h.approves

lemma keystone_of_rise (r : D.edict.Rise) :
    Keystone D.edict D.office :=
  h.keystone_of r h.approves

end Shell.Honest

namespace Deposit.Window

variable {v : Viewer M} {D : Deposit w.st v Q} (h : D.Window w)
    [HarborCore] [BillingLaw]

include h

theorem candle {x a} (l : Q.ledger.live x a)
    {r : Reel M Q.Yaw} (b : r.Reliable D.award w.st x a)
    {m} (dim : D.orchard.dim ≤ m)
    (E) {k} (g : Tendsto k w.st.U.f atTop) :
    (r.forge m x a).Candle w.st D.office.duo Q.ledger.heading (rate x a) E k := by
  intro t p Y A f setup press
  have u := h.toPosted.admits l b dim g p _ setup
    (press.single g p (fun _ => ()) (fun _ _ => rfl))
  exact ⟨(h.bills.paid _ _ setup u).plain,h.honest.licensed _ _ setup u⟩

end Deposit.Window
end OAI.NumberTheory.Langlands.LatticeModifications.Teller

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter PIT Wall Supply
open scoped Topology

variable {I : Type} {M : Machine I}

namespace PIT.Edict

/-- Launching on the strength of axis backing. -/
def Slipway {D ι : Type} [AddCommGroup D] (e : Edict M D ι) :=
  ∀ (p : Forge M) (θ), p.Backs θ e → p.Stocks e.st e.guard → p.Early e.st →
  ∀ r b, ManyRoles e.st.U r → BankZone e.st.U b →
  ∀ A, RoleSpare e.st.U A →
  ∀ x : Stamp M, x.Normal e.st →
    ∃ q, let l : Launch M D := ⟨p.n+1, θ 1, q⟩
    l.OK e r b ∧ apartFrom e.st A l.all ∧ e.st.Before l.all x.text ∧
      ∃ E k, Tendsto k e.st.U.f atTop ∧ p.Slice e.st E k θ 1 q

end PIT.Edict

namespace Teller

variable {R : Roster} {S : Wall.Shape R}
    {w : Wharf M} {Q : Counter S w.st.F}

lemma label_rate (Q : Counter S w.st.F) (z) :
    Q.ledger.heading.lab
      (rate (I := I) (Q.ledger.width z) (Q.ledger.yaw z) 1) = z := by
  change Q.ledger.label ((1:ℚ) • _) ((1:ℚ) • _) = _
  rw [one_smul,one_smul,Q.ledger.label_self]

lemma Shell.Honest.rise {D : Shell w Q} (h : D.Honest) (s : D.edict.Slipway) :
    D.edict.Rise := by
  intro z p r b hr hb A a x hx
  obtain ⟨_,u⟩ := h.credit _ _ (h.ledger.openAt_of_pos p)
  obtain ⟨_,i,j,k,-⟩ := s _ _ (u.backs Q D.office) u.stocks u.early
    r b hr hb A a x hx
  exact ⟨_,i,j,k,label_rate Q z,trivial⟩

namespace Deposit.Window

variable {v : Viewer M} {D : Deposit w.st v Q} (h : D.Window w)

include h

lemma scheduled (s : (D.edict w).Slipway) :
    (D.edict w).Rise (fun l => D.hot.Scheduled w.st l.fee l.q) := by
  intro z p r b hr hb A a x hx
  have l := h.toPosted.ledger.openAt_of_pos p
  obtain ⟨t,u⟩ := h.capital
  obtain ⟨d,e⟩ := u _ _ l
  let := h.ci
  have f := d.funds (t := D.teller) h.toPosted.ledger l rfl (h.guard ▸ e.stocks _)
  obtain ⟨_,i,j,k,E,y,g,sl⟩ := s _ _ (f.backs Q D.office) f.stocks f.early
    r b hr hb A a x hx
  refine ⟨_,i,j,k,label_rate Q z,?_⟩
  obtain ⟨Y,rad,setup,m,perf,adm⟩ :=
    h.toPosted.scheduled l d le_rfl g zero_lt_one sl
  refine ⟨Y,rad,setup,m,perf,adm,?_⟩
  change Q.ledger.heading.cone.Pos
      (Lab.qr (Q.ledger.heading.lab (rate _ _ 1)))
  rw [label_rate]
  exact p

open Lab
variable [BillingLaw]

lemma washes (d : Q.E) (z) (p : Q.Protected (qr z) d)
    (l : Launch M Q.Yaw) (u : D.hot.Scheduled w.st l.fee l.q) :
    D.office.Washes w.st Q.ledger.heading (Q.bill d) z l := by
  intro x a _ e c
  subst z
  obtain ⟨_,rad,setup,m,perf,adm⟩ := u
  refine ⟨_,rad,_,?_,h.bills.late d x a p _ m setup adm c⟩
  exact perf.mono fun _ hi v w k =>
    let ⟨t,f⟩ := hi v w k; ⟨t,f _⟩

theorem late [HarborCore] [OpenWater] (s : (D.edict w).Slipway)
    (d : Q.E) (z) (p : Q.Protected (qr z) d) :
    (D.edict w).Rise
      (fun l => ∀ᶠ y in 𝓝 z, D.office.Late (D.edict w) (Q.bill d) y l) := by
  intro t pos r b hr hb A a x hx
  obtain ⟨l,i,j,k,z',u⟩ := h.scheduled s t pos r b hr hb A a x hx
  refine ⟨l,i,j,k,z', ?_⟩
  filter_upwards [((Q.open_protected d).preimage continuous_qr).mem_nhds p] with y e
  exact h.honest.writes.late _ _ _ ⟨_,_,i⟩ (Q.accord.eff d) (h.washes d y e l u)

end Deposit.Window
end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
