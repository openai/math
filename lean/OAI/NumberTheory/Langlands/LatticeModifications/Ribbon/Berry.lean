module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.EagleBerth
public import OAI.NumberTheory.Langlands.LatticeModifications.Bid

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portable
public import OAI.NumberTheory.Langlands.LatticeModifications.Discharge

/-!
# Volume and sector earnings at a year

Raw interface for a Summit appointment at a chosen stage, using a
chosen unary coupon. Responsible only below integration with mandate
eligibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open AG Wall Peak Pillar PIT Supply ClockData _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
    {t : EaglePath s} {Ω : Set (Offset S.n K)} {σ : Summit t Ω}
variable {I : Type} {M : Machine I}

/-- A scene at a stage. -/
structure Course (σ : Summit t Ω) (M : Machine I) where
  wharf : Wharf M
  turret : Turret
  mask : ∀ i, M.Mask i
  feather : Feather s wharf.st.F
  d : wharf.st.F → ℚ
  i : σ.F.I

namespace Course
variable (C : Course σ M)

abbrev arena : Arena t.air.shape M :=
  ⟨C.wharf, C.turret, C.mask, σ.mount C.feather C.d C.i⟩

abbrev prices := σ.prices C.feather C.d C.i

def horiz (w : Qty) : S.clock.Jump → ℝ :=
  C.feather.horiz (C.arena.st.here w)

def nominal (w : Qty) (j : ℝ) : ℝ :=
  S.clock.contact s.w (S.clock.signed (S.clock.span (C.horiz w))) j

def bill (f : C.arena.m.Q.Yaw) : σ.F.bunker.Fee C.i :=
  C.arena.m.Q.costs.cost (qr f)

def pulse (e : σ.F.bunker.Fee C.i) (z u : ℝ) (f : C.arena.m.Q.Yaw) : Prop :=
  C.bill f = z • e + u • VDivR.scalar _

end Course

/-- All unary fees have imported burst sectors on either side of
the peak. Form supplied by Plume tour/jets and Summit waters. -/
def Blanket (σ : Summit t Ω) (m : Brocade t.air.shape) : Prop :=
  ∀ (b : Bool) (c : m.Seal t.D.A.D), ∃ c' : m.Seal σ.A.D, ∀ n,
    (∀ U, m.Portable t.D.A (σ.view b) c c' n U) ∧
    m.Trade σ.A c' n ∧
    ∀ ν, σ.A.D.Average ν → ∀ i,
      m.Burst σ.A c' n ν t.fan (σ.X i) (σ.crop ν i) (m.discharge t.fan)

def leg (t : EaglePath s) (U : Set t.D.A.D.Stone) : ℝ :=
  letI := t.D.A.D.action
  t.D.A.D.plaques.μ (t.D.A.D.etch ⁻¹' U)

/-- Picking frequency on each unary plaque.
(The property besides Averaging in Summit Alloy.) -/
def Marginal (σ : Summit t Ω) (ν : σ.A.D.Trace) : Prop :=
  ∀ (b : Bool) U, IsClopen U →
    ν.amount ((σ.view b).project ⁻¹' U) = leg t U

namespace Course
variable (C : Course σ M) {L : Lamps M} {P : C.arena.Envelope L} {k : C.arena.Pick}

def volume (r : ℝ) (w : Qty) (j : ℝ) : ℝ :=
  r * C.nominal w j

def extra (r : ℝ) (m : Brocade t.air.shape) (U : Set t.D.A.D.Stone)
    (w : Qty) (j z : ℝ) : ℝ :=
  r * (leg t U * m.discharge t.fan (t.air.rows (C.horiz w)) z j)


/-- Month literally priced by one chosen measure, with unit scaling. -/
def Tinted (a : Arena.Month P k) (ν : σ.A.D.Trace) : Prop :=
  a.q.rate * a.q.W = 1 ∧
    ∃ q, a = ⟨_, σ.orchard ν, C.prices.reprice (σ.sale ν), q⟩

structure Meets (a : Arena.Appointment P) (r : ℝ) : Prop where
  month (k : _) : (a.month k).Valid
  picks (k : _) : ∃ ν, σ.A.D.Average ν ∧ C.Tinted (a.month k) ν ∧ Marginal σ ν
  area : Area P r

variable [Serre.Available.{0}]

/-- Total reader volume, and the two earnings bounds for
each unary coupon admitting the pulse. -/
structure Pays (P : C.arena.Envelope L) (r : ℝ) : Prop where
  total (w j) :
    Total C.arena P.reader w j (C.volume r w j)
  tempo {m : Brocade t.air.shape} (blanket : Blanket σ m)
    {b : Bool} {Y : t.D.Rig} (d : σ.Deck b Y C.i)
    {c : m.Seal t.D.A.D} {n U e} (h : m.Prices c n U Y e) (hu : IsClopen U)
    (w j) :
    Tempo C.arena (lease P) P.reader w j (C.volume r w j)
      (C.pulse (d.transplant.fee e)) (n : ℕ) (C.extra r m U w j)

end Course

class BerryAPI [Serre.Available.{0}] : Prop where
  pays {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
    {t : EaglePath s} {Ω : Set (Offset S.n K)} {σ : Summit t Ω}
    {I : Type} {M : Machine I} {L : Lamps M} {C : Course σ M}
    {P : C.arena.Envelope L} {a : Arena.Appointment P} {r} :
    σ.Sound → C.arena.m.Good → P.Polish → C.Meets a r → C.Pays P r


namespace Course


variable [Serre.Available.{0}]
variable {L : Lamps M} {C : Course σ M} {P : C.arena.Envelope L} {r : ℝ}
variable {m : Brocade t.air.shape} {b : Bool} {G : Face}
variable (X : Crate t G) (dock : σ.Deck b X.Y C.i)

abbrev ramp (C : Course σ M) (X : Crate t G) (dock : σ.Deck b X.Y C.i) :=
  σ.ramp C.feather C.d X dock

def earn (C : Course σ M) (r : ℝ) (m : Brocade t.air.shape)
    (U : Set t.D.A.D.Stone) (w : Qty) (j z : ℚ) : ℝ :=
  C.volume r w j - C.extra r m U w j z

theorem Pays.duty (pay : C.Pays P r) (blanket : Blanket σ m)
    (zero : ∀ x j, m.discharge t.fan x 0 j = 0)
    (good : C.arena.m.IsRamp (C.ramp X dock))
    {c : m.Seal t.D.A.D} {n U e} (price : m.Prices c n U X.Y e) (clopen : IsClopen U)
    (ray : ℚ → X.Q.Yaw) (plus : X.Q.Yaw) {d : ℚ} (pos : 0 ≤ d)
    (raycost : ∀ z, X.Q.costs.cost (qr (ray z)) = (z : ℝ) • e)
    (pluscost : X.Q.costs.cost (qr plus) = ((d : ℝ)*(n:ℕ)) • VDivR.scalar _) :
    Duty C.arena (lease P) P.reader (C.earn r m U)
      (fun z => (C.ramp X dock).yaw (ray z)) ((C.ramp X dock).yaw plus) d := by
  have B (w j) : C.earn r m U w j 0 = C.volume r w j := by
    rw [earn,extra,Rat.cast_zero,zero,mul_zero,mul_zero,sub_zero]
  have temp w j := pay.tempo blanket dock price clopen w j
  have pass (z u : ℝ) (a : X.Q.Yaw)
      (h : X.Q.costs.cost (qr a) = z • e + u • VDivR.scalar _) :
      C.pulse (dock.transplant.fee e) z u ((C.ramp X dock).yaw a) := by
    erw [pulse,bill,good.good.cost_yaw good.mount.healthy,h,map_add,map_smul,map_smul]
    change z • _ + u • dock.transplant.fee _ = _
    rw [dock.scalar]
    rfl
  have pose (z : ℚ) := pass z 0 (ray z) (by rw [zero_smul,add_zero,raycost])
  constructor
  · intro w j
    rw [B]
    exact pay.total w j
  · intro w j s t le
    exact (temp w j).loose (pose s) (pose t) (Rat.cast_le.mpr le)
  · intro w j s
    rw [B,earn,sub_sub_cancel,← map_add]
    exact (temp w j).tight (pass _ ((d : ℝ)*(n:ℕ)) _ (by rw [map_add,map_add,raycost,pluscost]))
      (pose s) (Rat.cast_le.mpr (sub_le_self _ pos)) (by rw [sub_zero,Rat.cast_sub,sub_sub_cancel])

end Course

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
