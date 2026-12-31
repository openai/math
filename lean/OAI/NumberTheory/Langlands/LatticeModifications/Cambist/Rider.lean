module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Duplex
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pressing
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Fiat.Public

/-!
# Zoom adaptation

Adapts a policy and horizontal campaign to a Primetime preview
through a Sleeve slate. Each Book rerun uses its own booster,
requiring warmth over the rerun sweep. Unary pulse brightness
at the enlarged aperture (`Breezy`) powers both booster wings.
This file prepares the warmth hypotheses and rounds' payments.
No activation claims here.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open Wall AG FieldSetup MGL Filigree
open Supply PIT Cuisine Stereo Mandate Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}

variable {H : Head P}
  {I : Type} {M : Machine I}

section

namespace Policy

variable (q : Policy H)

/-- Capacity criterion, including slides via a subplaque. -/
def allow (b : Bool) (x : Qty) (z z' : ℚ) (Ω : Worth.Mask S) (δ : ℝ) : Prop :=
  0 < z ∧ 0 < z' ∧
  ∃ w : S.FanMap, w.Sub (q.mark (!b)) ∧
    (∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ (∀ i, γ ≤ P.s.w i) ∧ (q.j : ℝ) < ((z : ℝ) - z') * γ) ∧
    (∀ d ∈ closure (Ω : Set _), w.Slides (q.mark b) (if b then d else d⁻¹)) ∧
    δ = xi H.rise q.lounge.weave w P.s.w q.j P.F P.t.colors x z' Ω

/-- The Primetime SKU at this policy. -/
def zoom : Primetime.Zoom (twin P) (Worth.Mask S) where
  σ := strait P q.τ
  aperture _ := q.a
  d _ := S.clock.totalDim
  xi := q.invoice
  cross b _ := q.passage b
  allow := q.allow

variable (r : Cab M P) (k : Primetime.Booth r.bare)

/-- The local slate. Both wings are lit. Width aperture is the
station knob; in particular torch syntax does not vary across rounds. -/
def slate : Sleeve.Slate r where
  lease := q.letAt
  cross b _ := q.passage b
  allow := q.allow
  xi := q.invoice
  intent b := ⟨XP.Live (P.side b) q.a,S.clock.totalDim,True,q.a,k b⟩

lemma plan_eq [Serre.Available.{0}] (u) :
    (q.slate r k).plan u = q.zoom.plan (r.station P.F) k (fun _ => u) := by
  unfold Sleeve.Slate.plan Primetime.Zoom.plan
  congr 1 <;> funext b <;> cases b <;> rfl

end Policy

abbrev Book.spindle (e : Book H) : Sleeve.Spindle P :=
  ⟨H,e.rig,e.ray⟩

/-- A horizontal series. Only lock in the shelf across masks and rounds. -/
@[instance_reducible]
def Policy.boost (q : Policy H) (e : ℕ → Book H) : Sleeve.Boost P where
  spindle i := (e i).spindle
  d i _ := (e i).d
  choose o := o.L = q.L
  earn {_ Ω} _ b x z := q.invoice b x z Ω

variable {q : Policy H} {e : ℕ → Book H} {W : ℝ}

variable (r : Cab M P) (J : UFrame ℕ)
  (k : Primetime.Booth r.bare) (sh : Shades r.lamp r.bare.lamp)

/-- Unary plates furnish all warmth needed. -/
def Breezy (q : Policy H) (e : ℕ → Book H)
    (r : Cab M P) (J : UFrame ℕ)
    (k : Primetime.Booth r.bare) (sh : Shades r.lamp r.bare.lamp) :=
  ∀ b, ∃ wide, Sleeve.Wind ((q.slate r k).side b) J q.A wide
    ((q.boost e).plates r b) (fun i => (e i).d) sh

lemma Series.warm [HaveLocale] (h : Series e q W)
    (tail : J.f ≤ atTop) (breeze : Breezy q e r J k sh) :
    (q.boost e).Warm J (q.slate r k) sh where
  dim _ := le_rfl
  yaw {_ _ _} t := .of_forall fun i => (h.posted i).live_turn _ t
  supports t := t.white.supports
  light _ := trivial
  white t := t.wide.1
  lit b _ := by
    obtain ⟨wide,w⟩ := breeze b
    refine ⟨q.A,wide,fun i => (e i).d, w, ?_, h.null.rat.mono_left tail,
      .of_forall fun _ => le_rfl, fun t => t, ?_⟩
    · exact .of_forall fun i => ⟨(h.posted i).eff _, (h.posted i).live _⟩
    · intro x u t
      filter_upwards [(h.funded t).filter_mono tail] with i hi
      intro v hv
      have a := (hi v hv b).xp
      rw [yaw,ite_eq_left rfl] at a
      cases b <;> exact a
  dead {Ω _ _ _} thin _ := by
    have z : area Ω = 0 :=
      le_antisymm ((area_self Ω).ge.trans (not_lt.mp thin)) MeasureTheory.measureReal_nonneg
    exact mul_eq_zero_of_left z _
  close {Ω b x u} _ _ ε he := by
    filter_upwards [(h.income b x u Ω he).filter_mono tail] with i hi
    intro o _
    refine ⟨?_, ?_⟩
    · intro v _ lo hi'
      change u - 2 * (e i).d ≤ v at lo
      change v ≤ u + 2 * (e i).d at hi'
      exact (hi v (abs_le.mpr ⟨by linarith,by linarith⟩)).le
    · change |q.invoice b x u Ω - q.invoice b x u Ω| ≤ ε
      simpa using he.le

end

/-!
## Aperture at a round

In the horizontal rerun campaign we split the width between the
two slots, assigning yaw to one slot. On a lease and once the
reserve is sufficiently fine for it we halt (can pay on both
sides of this split), even through bumps.

Also sets up the remaining roundwise inputs for activation:
* Paid: geometry match for this Era.
* Crossed: transverse carrier on crossing masks.
-/

section

open Sleeve

variable {q : Policy H} {e : Book H}
  {b : Bool} {x : Qty} {z : ℚ}

lemma Policy.Signed.sector (s : q.Signed) (hx : q.letAt b x z) (c : Bool) :
    sector (P.side c) x = piece P x c := by
  have w := (lease_part s.shelf.sound s.pos hx c).wide.1.supports
  have w' : (P.side c).supports (piece P x c) := by cases c <;> exact w
  have pw : (P.side c).pack (piece P x c) = (P.side c).pack x :=
    funext fun i => piece_coord s.shelf.good x c i.property
  rw [Sleeve.sector, ← pw, w'.extend_pack]

variable {Ω : Worth.Mask S}
  (o : Round e.spindle Ω) (r : Cab M P) (a : Staff M)

/-- At a pose we pay just one slot yaw. On the other slot ray we pay zero.
Write both components of the steppe on the rays (also at zero),
including the splitting of the width into the two pieces. -/
lemma Policy.Signed.seat (s : q.Signed) (hx : q.letAt b x z) (u : ℚ) :
    (o.yaw r a).seat b x u =
    ⟨piece P x false, piece P x true,
      e.ray false (yaw b u false), e.ray true (yaw b u true)⟩ := by
  unfold YawPair.seat
  rw [steppe_eq]
  rw [← s.sector hx false, ← s.sector hx true]
  cases b <;> simp only [yaw, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, map_zero] <;> rfl

variable {W : ℝ}

lemma Book.Posted.halt (s : e.Posted q W) (hx : q.letAt b x z)
    (f : Funded q e b x z) (hl : o.L = q.L) :
    Halt (o.j.duo r a) q.j e.d b ((o.yaw r a).ray b) x z where
  balanced := sector_pair s.shelf.good.disjoint hx.wide.1.supports
  nn := hx.nonneg
  reserve := s.run
  fits {u} hu := by
    change Seat.Fits _ _ ((o.yaw r a).seat b x u)
    rw [s.toSigned.seat o r a hx]
    refine ⟨?_, ?_, ?_⟩
    · cases b
      · exact .inr (map_zero (e.ray true))
      · exact .inl (map_zero (e.ray false))
    · change (e.Q false).ledger.live
        (piece P x false - overhead o.L q.j false) _
      rw [hl]
      exact (f u hu false).margin
    · change (e.Q true).ledger.live
        (piece P x true - overhead o.L q.j true) _
      rw [hl]
      exact (f u hu true).margin

variable [Serre.Available.{0}]

section
variable (q)

abbrev Stops (b : Bool) (x : Qty) (z : ℚ) :=
  let p := press r a o.j
  Stop p.B p.duo p.crest q.j e.d b ((o.yaw r a).ray b) x z (fun u => q.invoice b x u Ω)

def Paid : Prop :=
  let p := press r a o.j
  ∀ b, Rail p.B p.duo p.crest q.j e.d b ((o.yaw r a).ray b) (q.earns b Ω)

def Crossed : Prop :=
  ∀ {b z z'}, q.passage b z z' Ω →
  ∀ {x}, Stops q o r a b x z → Stops q o r a (!b) x z' →
  Crossing (press r a o.j).B (r.station P.F) q.j (o.yaw r a) (fun _ => e.d) b x z z'

end

variable {r a o}

lemma Book.Posted.stops (s : e.Posted q W) (hx : q.letAt b x z)
    (f : Funded q e b x z) (hl : o.L = q.L) (paid : Paid q o r a) :
    Stops q o r a b x z := by
  have k := stop_of_rail (s.halt o r a hx f hl) (paid b)
  have eq : q.earns b Ω (sector (P.side false) x) (sector (P.side true) x)
      = (fun u => q.invoice b x u Ω) := by
    funext u
    rw [s.toSigned.sector hx, s.toSigned.sector hx, q.earns_piece _ s.shelf.good]
  unfold Stops
  rw [← eq]
  exact k

lemma Series.poised [HaveLocale] {e : ℕ → Book H}
    (s : Series e q W)
    (k : Primetime.Booth r.bare) {c : Census} {g : Sovereign}
    {J : UFrame ℕ} (tail : J.f ≤ atTop)
    (activate : ∀ (i) {Ω}, Thick Ω → ∀ o : Round (e i).spindle Ω,
      o.L = q.L → o.j.Valid c g → Paid q o r a ∧ Crossed q o r a) :
    (q.boost e).Poised J (q.slate r k) c g q.j (press r a) where
  stops pos hx := by
    filter_upwards [(s.funded hx).filter_mono tail] with i f
    intro o hl val
    exact (s.posted i).stops hx f hl (activate i pos o hl val).1
  crosses pos _ _ hp := .of_forall fun i o hl val => (activate i pos o hl val).2 hp

end

/-!
## Turning the unary payments into bilateral earnings on both wings
-/

section

open Sleeve Ribbon.Fiat
open scoped Flume

variable [Flume]

def Policy.Aglow (q : Policy H) : Prop :=
  ∃ f : (P.s.q.oneShape false (H.neutral false)).Flare,
    Flame f ∧ f.toBrocade = q.lounge.weave

variable [HaveLocale]
  {q : Policy H} {e : Book H}

omit [Flume] in
lemma Policy.earns_fiat (q : Policy H) (b : Bool) (Ω : Worth.Mask S) :
    q.earns b Ω =
    fun x y (z : ℚ) =>
      Worth.mass Ω Ω * (Ribbon.gross P.s q.j (total P x y) -
        Ribbon.debit (q := P.s.q) (b := H.neutral false) q.lounge.weave
          ((l.setting Unit).legVol (q.commission b).U)
          P.s.w q.j (total P x y) z) := by
  have leg : (l.setting Unit).legVol (q.commission b).U = (q.mark b).mass :=
    q.legRate_eq b
  rw [leg, area_self]
  rfl

omit [Flume] [HaveLocale] in
lemma Book.axis_cost (e : Book H) (b : Bool) (z : ℚ) :
    cost (e.ray b z) = (z : ℝ) • (e.wing b).a.fee := by
  rw [Rat.cast_smul_eq_qsmul]
  exact (e.wing b).a.cost_ray z

variable [Serre.Available.{0}]
  {Ω : Worth.Mask S} {o : Round e.spindle Ω}
  {r : Cab M P} {a : Staff M}

lemma Book.Posted.paid
    (s : e.Posted q r.W)
    (flare : q.Aglow)
    (active : Activated o.j r a) :
    Paid q o r a := by
  obtain ⟨f,flame,fw⟩ := flare
  have enough : r.W ≤ (e.d : ℝ) * (e.n : ℕ) * H.D.stamp.depth := by
    rw [mul_assoc]; exact s.buffer.le
  intro b
  have cp : IsClopen (q.commission b).U := (q.mark b).clopen_coin l
  obtain ⟨c,pr⟩ : ∃ c, f.toBrocade.Prices c e.n (q.commission b).U
      ((e.rig b) : H.D.Rig) (e.wing b).a.fee := by
    rw [fw]; exact ⟨(q.commission b).stamp, s.spends b⟩
  rw [q.earns_fiat, ← fw]
  cases b
  · exact active.rail (b := false) (ray := e.ray false)
      flame pr cp (e.axis_cost false) s.run enough s.shelf.pos
  · exact active.rail (b := true) (ray := e.ray true)
      flame pr cp (e.axis_cost true) s.run enough s.shelf.pos

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
