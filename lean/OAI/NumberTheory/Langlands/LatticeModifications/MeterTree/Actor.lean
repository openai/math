module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Aligned

/-!
# Turning zip-lanes into ready diagrams

A separate dispatch for each lane; insertion tactics know only their own trajectory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open ArithmeticGeometry.Langlands

open Fr Rates Matrix _root_.OAI.NumberTheory.Langlands.Witt Real

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {T : MeterTree} {D L : ℕ} {m : ℤ} {F : T.Tariff}

local notation "V" => ι → FrameC p
local notation "A" => AinfC p

/-- A lane dispatch. -/
structure Actor (D L : ℕ) (m : ℤ) (F : T.Tariff) (l : T.Lane)
    (Y : ℕ → Fr p ι) (Z : T.Path → Fin (T.B+1) → Submodule A (ι → FrameC p)) : Prop where
  bound (k) (hk : k ≤ L) : FitsIn ((T.b:ℤ)*k) (columnsOf (Y k)) (columnsOf (Y 0))
  cap (w) (hw : w.length ≤ L) (j) : FitsIn 1 (Z w j) (columnsOf (Y w.length))
  root : Z [] 0 = columnsOf (Y 0)
  next (w) (hw : w.length < L) : Z (none::w) 0 = Z w (Fin.last _)
  insert (e : T.Edge) (hl : e.lane = l) (he : e.path.length < L) :
    Portico (Z e.path e.slot.castSucc) (columnsOf (Y (e.path.length+1)))
      (Z e.path e.slot.succ) (Z (some e.slot::e.path) 0)
      (((p:ℚ)^e.twist) • LinearMap.id) (F.read l e.path e.slot)
      (phase p D m e.path.length * F.loss l e.path e.slot)
  opac (w) (hw : w.length < L) (i) (v : ι → FrameC p) (q : ℚ)
      (hv : (p : ℚ) • v ∈ columnsOf (Y (w.length+1)))
      (hq : boxBracket p q • v ∈ Z (some i::w) 0) :
    v ∈ Z (some i::w) 0

def Acting (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (T : MeterTree) :=
  ∀ D L m (F : T.Tariff) l Y,
    Trajectory (p := p) (ι := ι) D L m (F.read l) (F.loss l) Y →
    ∃ Z, Actor D L m F l Y Z

namespace Cast

variable (c : Cast p ι T)

def I (i : T.Row) : ℝ := deg (c.X i) - (deg (c.U i) : ℝ)

def ticket : T.Ticket := c.F.ticket ((p : ℝ)^c.D) ((p : ℝ)^c.m)

def upper (i) := columnsOf (c.U i)
def lower (i) := columnsOf (c.X i)

def seed (Y : T.Lane → ℕ → Fr p ι) (i : T.Row) :=
  columnsOf (Y i.2 (T.level i.1))

lemma phase_eq (k : ℕ) :
    (p : ℝ)^c.m * (((p : ℝ)^c.D)⁻¹)^k = c.ph k := by
  have h : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [ph, phase, zpow_sub₀ h, mul_comm (k:ℤ), zpow_mul]
  simp [div_eq_mul_inv]

lemma normalLoss (q) :
    c.ticket.normalLoss q = c.ph (T.level q) * c.F.normalLoss := by
  rw [← phase_eq]; rfl

lemma loss (e) :
    c.ticket.loss e = c.ph e.path.length * c.F.loss e.lane e.path e.slot := by
  rw [← phase_eq]; rfl

variable (Y : T.Lane → ℕ → Fr p ι)
variable (Z : T.Lane → T.Path → Fin (T.B+1) → Submodule (AinfC p) (ι → FrameC p))

structure Live : Prop extends c.Aligned Y where
  actor (l) : Actor c.D c.L c.m c.F l (Y l) (Z l)

namespace Live

variable {c Y Z} (h : c.Live Y Z)
include h

lemma seed_room (l k) (hk : k ≤ c.L) (i) :
    FitsIn (-1) (columnsOf (Y l k)) (columnsOf (c.U i)) := by
  apply ((((h.actor l).bound k hk).trans (h.bound l)).trans (h.room i)).mono
  have hb := hk.trans h.fit.le
  have : (T.b : ℤ) * k ≤ T.b * (T.N : ℤ) := by gcongr
  linarith [h.large]

lemma carry_le (l w) (hw : w.length ≤ c.L) (j i) :
    Z l w j ≤ columnsOf (c.U i) :=
  (((h.actor l).cap w hw j).trans (h.seed_room l _ hw i)).le (by decide)

variable [DegreeAPI p] [SpanAPI p]

lemma feed :
    Feed c.coil c.res c.g c.ticket (exp c.u) c.L c.upper c.lower c.I (seed Y) := by
  refine ⟨fun i => rail_columns (h.upper i), ?_, ?_⟩
  · intro hp q hq
    obtain ⟨h1, h2⟩ := h.unary hp
    refine ⟨(h.single hp q hq).match_columns (h.upper _) ((h.seed_room _ _ hq _).le (by decide))
      (exp_pos _) (h.toPadded.pos q hq).le ?_, ?_, ?_⟩
    · rw [w, mul_comm (need ..), ← mul_assoc, ← exp_add]; simp
    · simp [ticket, Tariff.ticket, h1]
    · rw [c.normalLoss, h2, mul_zero]
  intro hp q hq
  obtain ⟨k, hk, hk'⟩ := h.scalar hp q
  have hk1 : 1 ≤ c.K := by
    have : 0 ≤ (T.b:ℤ) * T.N := by positivity
    linarith [h.large]
  rw [c.normalLoss]
  exact (h.paired hp q hq).normal (h.normal hp q hq) (h.fit.need_pos q hq)
    (h.fit.normal q).1 rfl rfl (h.tighter _ _ hq) (h.upper _) (h.upper _)
    ((h.seed_room _ _ hq _).le (by decide)) ((h.seed_room _ _ hq _).le (by decide))
    (h.nmap hp q) hk hk' hk1 (h.room _) (h.room _)

lemma degree (q) (hq : T.level q ≤ c.L) (l : T.Lane) :
    (deg (Y l (T.level q)) : ℝ) =
      deg (c.X (q, l)) + T.sign l * (c.F.normal:ℝ) := by
  have hw := h.toPadded.pos q hq
  cases hp : T.pair
  · rw [lane_eq hp l, (h.unary hp).1, (h.single hp q hq).degree hw]; simp
  obtain ⟨h1, h2⟩ := (h.paired hp q hq).degree (hw.trans_le (h.toPadded.le _)) hw
  rcases lane_cases l with rfl|⟨_, rfl⟩
  · simpa [sign]
  · rw [h2]; simp [sign]

lemma insert :
    Insert c.coil c.res c.ticket (exp c.u) c.L c.upper c.I (seed Y) Z := by
  refine ⟨fun l => (h.actor l).root, fun l => (h.actor l).next, ?_, ?_⟩
  swap
  · intro e he; rw [c.loss]; exact h.price e he
  intro e he
  have hh := (h.actor _).insert e rfl he
  have hl : (some e.slot :: e.path).length ≤ c.L := he
  have sle := (h.seed_room e.lane _ he e.dst).le (by decide)
  rw [c.loss]
  have eq : c.I e.dst + c.ticket.delta e =
      ((deg (Y e.lane (e.path.length+1)) : ℝ) - deg (c.U e.dst)) -
        c.F.read e.lane e.path e.slot := by
    have eq : (deg (Y e.lane (e.path.length+1)) : ℝ) =
      deg (c.X e.dst) + T.sign e.lane * (c.F.normal:ℝ) :=
        h.degree (some e) he e.lane
    rw [eq]; simp only [I, ticket, Tariff.ticket]; ring
  rw [eq]
  refine hh.comparator (h.emap e) (h.carry_le _ _ he.le _ _) (h.carry_le _ _ hl _ _) ?_
    (rail_columns sle)
  intro v q hv hq
  refine (h.actor _).opac _ he _ _ _ ?_ hq
  apply opaque_columns sle _ q
  · rw [Nat.cast_smul_eq_nsmul]; exact Submodule.toAddSubmonoid _ |>.nsmul_mem hv _
  · rw [smul_comm]
    have h' := (h.actor _).cap _ hl _ _ hq
    rwa [zpow_one] at h'

end Live

lemma ready {c : Cast p ι T} [DegreeAPI p] [SpanAPI p] (act : Acting p ι T)
    (hp : c.Padded) (hs : Scene c.D c.L c.m c.a c.F c.X c.d c.w) :
    Ready c.coil c.g c.ticket (exp c.u) c.L c.upper c.lower c.I := by
  obtain ⟨h1, Y, h2, h3, h4⟩ := hs
  obtain ⟨Y', hy⟩ := hp.align (Y := Y) ⟨h1, h2, h3, h4⟩
  choose Z hz using fun l => act _ _ _ c.F _ _ (hy.lane l)
  have h : c.Live Y' Z := ⟨hy, hz⟩
  exact ⟨_, _, _, hp.fit, h.feed, h.insert⟩

end Cast
end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
