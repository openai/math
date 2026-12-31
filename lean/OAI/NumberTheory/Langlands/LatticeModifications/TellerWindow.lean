module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Shelter
public import OAI.NumberTheory.Langlands.LatticeModifications.Deposit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind

/-!
# Ordinary billing

The local consequences of a deposit before any tester analysis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open PIT Pillar Supply Lab Wall

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}
    {D : Deposit s v Q}

/-- Every role-spare word is admissible for trim. -/
def Uncut (s : Station I) := ∀ A, RoleSpare s.U A → s.trim A

variable (D)

@[instance_reducible] def hot : Schedule M Q.Yaw where
  admits fee _ _ f :=
    D.teller.schedule.admits fee f ∧ Q.ledger.heading.pos fee.width fee.yaw

structure Bills : Prop where
  regular : D.office.duo.Regular s Q.ledger.heading
  scalar {d a k} : D.teller.emits d a k →
    a.Pays s Q.ledger.heading D.office d k
  separates (scopeY) {n} (d : Fin n → Q.Yaw) :
    Q.Squares Q.bill d → D.office.Separates s scopeY Q.ledger.heading d
  paid : D.teller.schedule.Paid s Q.ledger.heading D.office
  late (d : Q.E) (x a) : Q.Protected (qr (Q.ledger.label x a)) d →
    D.hot.Late s Q.ledger.heading D.office d.val x a
  quote {x b} : Q.ledger.live x b → s.pad = 0 →
    D.office.duo.Quote s x b (D.q.rate * (D.q.W * D.orchard.gross (D.q.ink x)))

lemma Bills.paid_hot {D : Deposit s v Q} (g : D.Bills) :
    D.hot.Paid s Q.ledger.heading D.office := by
  intro _ fee _ _ f u hp
  exact g.paid fee f u hp.1

class BillingLaw : Prop where
  bills {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}
    {D : Deposit s v Q} : D.Posted → Aboard s v.lamp → Uncut s → D.Bills

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

/-!
# Open window at a wharf
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply Wall

theorem Ledger.injective {F : Face} {D ι : Type} [AddCommGroup D] [Module ℚ D]
    (L : Ledger F D ι) : L.heading.Injective F := by
  intro x y a b sx sy h
  change L.label x a = L.label y b at h
  constructor
  · rw [←L.width_label sx a,←L.width_label sy b,h]
  · rw [←L.yaw_label x a,←L.yaw_label y b,h]

namespace Teller

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}

open scoped NNRat

/-- A single valuation shell: a teller and the office observing it. -/
structure Shell (w : Wharf M) (Q : Counter S w.st.F) where
  teller : Teller M Q.Yaw
  office : Office M Q.Yaw
  dim : ℕ

namespace Shell

variable {w : Wharf M} {Q : Counter S w.st.F} (D : Shell w Q)

@[instance_reducible] def edict := D.teller.edict w Q D.office

/-- Criteria still satisfied restricting to a fee quote. -/
structure Honest : Prop where
  healthy : Q.Healthy
  one : w.st.F.HasOneSlot
  wharf : w.Basic
  ci : w.st.U.CI
  guard : w.guard = .any M
  aboard : Aboard w.st D.office.lamp
  floor : unitFloor w.st D.office.lamp
  credit : D.teller.Credit w D.dim Q
  regular : D.office.duo.Regular w.st Q.ledger.heading
  high (x) : w.st.F.White x → OrdLE w.st x ⊤ (D.office.duo.hi 0)
  paid : D.teller.schedule.Paid w.st Q.ledger.heading D.office
  scalar {d a k} : D.teller.emits d a k →
    a.Pays w.st Q.ledger.heading D.office d k
  separates {n} (d : Fin n → Q.Yaw) : Q.Squares Q.bill d →
    D.office.Separates w.st w.st.Open Q.ledger.heading d
  sun (p : ℚ≥0) : 0 < p → ∃ a, D.teller.emits (p • Q.costs.scalar.val) a false
  kill (p : ℚ≥0) : 0 < p → ∃ n : ℕ, 0 < n ∧
    ∃ a, D.teller.emits (n • (p • Q.costs.scalar.val)) a true

lemma basis_le :
    basis w.st Q.ledger.heading D.office ≤ D.edict.toOrders := by
  constructor <;> intros <;> left <;> left <;> left <;> assumption

namespace Honest

variable {D} (h : D.Honest)
include h

lemma ledger : Q.ledger.Valid :=
  h.healthy.valid_ledger h.one

lemma live_white {x} (b : w.st.F.White x) : Q.ledger.live x 0 := by
  apply h.healthy.live_hor b.supports b.nonneg
  rintro rfl
  obtain ⟨r,eq⟩ := h.one
  obtain ⟨_,p⟩ := b.positive r (by simp [eq])
  exact lt_irrefl _ p

lemma ray : D.office.Ray w.st Q.ledger.heading := by
  let x := w.st.F.extend (1 : w.st.F → ℚ)
  have l : Q.ledger.live x 0 := by
    apply h.healthy.live_hor (w.st.F.supports_extend _)
      (Face.extend_nonneg (fun _ => zero_le_one))
    intro e
    obtain ⟨r,eq⟩ := h.one
    obtain ⟨k,f,-⟩ := Finset.mem_image.mp (show r ∈ w.st.F.slots by simp [eq])
    simpa [x,f,Face.extend_apply] using congrFun e k
  refine ⟨x,fun t p => ?_⟩
  have g := h.ledger.live_smul p l
  rw [smul_zero] at g
  exact ⟨g,h.high _ (h.ledger.heading.bright g).1⟩

lemma basic : D.edict.Basic :=
  ⟨h.wharf,h.ledger.heading⟩

lemma radiant {d : Q.E} {k}
    (em : ∃ c, D.teller.emits d.val c k) :
    Q.Radiant D.edict Q.bill d k := by
  obtain ⟨c,p⟩ := em
  refine ⟨c,?_,?_,?_⟩
  · change w.guard.OK _ _
    rw [h.guard]
    exact Filter.Eventually.of_forall (fun _ _ _ _ => trivial)
  · intro q u
    apply (motion_iff ..).mpr
    exact .inr (.inr (.ray c d.val q k p u))
  · rintro rfl
    apply (shot_iff ..).mpr
    exact .inr (.block c d.val p)


lemma bond : Q.Bond D.edict Q.bill where
  healthy := h.healthy
  basic := h.basic
  accord := Q.accord
  scalar _ p := h.radiant (h.sun _ p)
  kill := by
    obtain ⟨_,p,a,g⟩ := h.kill 1 one_pos
    rw [one_smul] at g
    exact ⟨_, p, h.radiant ⟨a,g⟩⟩

lemma keystone_of (rise : D.edict.Rise)
    (approve : D.office.Approves w.st w.st.Open Q.ledger.heading D.edict.toOrders) :
    Keystone D.edict D.office :=
  ⟨h.basic,h.guard,Q.ledger.injective,rise,h.aboard,h.floor,h.regular,
    h.ray,D.basis_le,approve⟩

end Honest
end Shell

namespace Deposit

variable {v : Viewer M} (w : Wharf M) {Q : Counter S w.st.F}

@[instance_reducible] def shell (D : Deposit w.st v Q) : Shell w Q :=
  ⟨D.teller,D.office,D.orchard.dim⟩

/-- Conditions at a single wharf. -/
structure Window (D : Deposit w.st v Q) : Prop extends D.Posted where
  wharf : w.Basic
  ci : w.st.U.CI
  guard : w.guard = .any M
  aboard : Aboard w.st v.lamp
  floor : unitFloor w.st v.lamp

namespace Window

variable {w} {D : Deposit w.st v Q} (h : D.Window w)

include h

lemma bills [BillingLaw] : D.Bills :=
  BillingLaw.bills h.toPosted h.aboard h.aboard.trim

theorem honest [BillingLaw] : (D.shell w).Honest where
  healthy := h.healthy
  one := h.one
  wharf := h.wharf
  ci := h.ci
  guard := h.guard
  aboard := h.aboard
  floor := h.floor
  credit := h.toPosted.credit h.ci h.guard
  regular := h.bills.regular
  high := h.high
  paid := h.bills.paid
  scalar := h.bills.scalar
  separates := h.bills.separates _
  sun _ p := h.toPosted.emits _ p
  kill p pos := by
    change ∃ n : ℕ, _ ∧ ∃ _, D.teller.emits _ _ true
    by_cases z : Q.costs.scalar.val = 0
    · exact ⟨1,one_pos,by simpa [z] using h.toPosted.kill true⟩
    obtain ⟨n,big⟩ := exists_nat_gt ((D.large : ℚ≥0) / p)
    have big := (div_lt_iff₀ pos).mp big
    have posn := (lt_of_le_of_lt zero_le big)
    refine ⟨n,Nat.cast_pos.mp (pos_of_mul_pos_left posn pos.le), ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ≥0, smul_smul]
    exact ⟨_, _, posn, (z · |>.elim), rfl, rfl, fun _ =>
      h.toPosted.large_enough.le.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast big.le) h.tiler.pos.le)⟩

end Window
end Deposit
end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
