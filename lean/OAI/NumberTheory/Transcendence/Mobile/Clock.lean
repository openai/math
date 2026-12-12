module

public import OAI.NumberTheory.Transcendence.Mobile.Algebra
public import OAI.NumberTheory.Transcendence.Mobile.Carry
public import OAI.NumberTheory.Transcendence.Mobile.Spec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox

variable {e : Layout}

lemma one_le_s (e : Layout) : 1 ≤ (e.s : ℝ) := by
  exact_mod_cast (Nat.succ_le_of_lt e.valid.b_pos).trans e.valid.b_le

lemma log_cardB (e : Layout) : log (Fintype.card e.B) ≤ e.s :=
  (Real.log_le_self (by positivity)).trans (by exact_mod_cast e.valid.b_le)

/-- Data underlying a localization. -/
structure Net (w : e.WorldData) (R : ℝ) where
  F : Bool → e.J → GL e.B ℤ
  U : Bool → e.B → Matrix e.J e.J ℂ
  wide : (e.s : ℝ) ≤ R
  bounded : ∀ v i, GLBound R (F v i)
  valid : w.Valid
  active v a i j : U v a i j ≠ 0 →
    glCast e.Z (F (!v) i * (F v j)⁻¹) =
      w.handle (!v) i * (w.handle v j)⁻¹

variable {w : e.WorldData} {R : ℝ}

namespace Net
variable (f : Net w R)

/-- Comparison map for the flat frame. -/
def chart (v : Bool) (j : e.J) : GL e.B ℂ :=
  w.P v * glCast ℂ (f.F v j)

/-- Map from handle coordinates to the flat frame. -/
def port (v : Bool) (j : e.J) : GL e.B e.Z :=
  (glCast e.Z (f.F v j))⁻¹ * w.handle v j

/-- Compare two charts. -/
def hop (v : Bool) (i j : e.J) : GL e.B ℂ :=
  f.chart (!v) i * (f.chart v j)⁻¹

def move (v : Bool) (a : e.B) : e.MoveMat ℂ :=
  w.fromFrames v f.F (f.U v a)

structure Local (m : e.Machine ℂ) : Prop where
  handle : m.handle = w.handle
  r : m.r = w.r
  step : m.move = f.move

include f

lemma range_one : 1 ≤ R := e.one_le_s.trans f.wide

lemma log_le : log (Fintype.card e.B) ≤ R := e.log_cardB.trans f.wide

lemma bound_chart (v j) : GLBound (3*R) (f.chart v j) :=
  ((f.valid.P_bound v).mul (f.bounded v j).complex).mono (by linarith [f.wide, f.log_le])

lemma port_eq {v a i j} (h : f.U v a i j ≠ 0) :
    f.port (!v) i = f.port v j := by
  rw [port, port, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul]
  simpa only [map_mul, map_inv] using (f.active v a i j h).symm

lemma hop_eq (v i j) :
    f.hop v i j = w.action v (f.F (!v) i * (f.F v j)⁻¹) := by
  simp [hop, chart, World.action, mul_assoc]

lemma blk_move (v a i j) :
    blk (f.move v a) i j = f.U v a i j • registerMat e (f.hop v i j).val := by
  rw [hop_eq]
  rfl

lemma blk_step {m} (hm : f.Local m) (v a s t) :
    blk (m.op (.step v a)) s t =
      if s.1 = t.1 then f.U v a s.2 t.2 • registerMat e (f.hop v s.2 t.2).val
      else 0 := by
  rw [Machine.op, blk_copied, hm.step, blk_move]

end Net

lemma exists_net {u precision} (hw : w.Valid) (hr : (e.s : ℝ) ≤ R)
    (h : w.LocalAt u R precision) :
    ∃ f : Net w R, ∀ v a,
      Near (e.moveRank e.B e.J) (-precision) (w.atPlace refHom u v a) (f.move v a) := by
  obtain ⟨F, hf, hu⟩ := h
  choose U hU hn using hu
  exact ⟨⟨F, U, hr, hf, hw, hU⟩, hn⟩

/-- Add a sample increment. -/
def Machine.nudge (m : e.Machine ℂ) (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) :
    e.Machine ℂ :=
  { m with tagLabel := fun i => m.tagLabel i + reduce e.n (d i)
           η := fun i => m.η i - P • frac e.n (d i) }

lemma Net.Local.nudge {f : Net w R} {m} (hm : f.Local m) (P d) :
    f.Local (m.nudge P d) :=
  ⟨hm.handle, hm.r, hm.step⟩

namespace ClockShift
variable (f : Net w R) (d : e.SampleIdx → e.B → ℤ)

/-- Clock in the finite flat frame. -/
def tick (k : GL e.B e.Z) (i : e.Slot) : e.B → e.Z :=
  k • (i.S *ᵥ reduce e.n (d i.tag))

/-- Integral vector used for the change, in Betti coordinates. -/
def jump (v : Bool) (s : e.Sector) : e.B → ℤ :=
  f.F v s.2 • sawVec (10 * R) (tick d (f.port v s.2) s.1)

def offset (v : Bool) (s : e.Sector) : e.B → ℂ :=
  -(w.P v • frac e.n (jump f d v s))

def slot (r : ℝ) (k : GL e.B e.Z) : Equiv.Perm e.Slot where
  toFun i :=
    { i with u := i.u + k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  invFun i :=
    { i with u := i.u - k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  left_inv i := by simp [tick]
  right_inv i := by simp [tick]

def perm (v : Bool) : Equiv.Perm e.Sector where
  toFun s := (slot d R (f.port v s.2) s.1, s.2)
  invFun s := ((slot d R (f.port v s.2)).symm s.1, s.2)
  left_inv s := by simp
  right_inv s := by simp

def dress : e.Dress ℂ :=
  fun v => ⟨perm f d v, fun s => AGL.shift (offset f d v s)⟩

lemma bound_jump (v s) : VecSmall (-8 * R) (frac e.n (jump f d v s)) := by
  rw [jump, frac_gsmul]
  exact ((sawVec_bound _ _).gsmul (f.bounded v s.2).complex).mono (by linarith [f.log_le])

lemma bound_offset (v s) : VecSmall 0 (offset f d v s) :=
  ((bound_jump f d v s).gsmul (f.valid.P_bound v)).neg.mono (by
    linarith [f.wide, f.log_le, f.range_one])

lemma offset_eq (v s) :
    offset f d v s = -(f.chart v s.2 •
      frac e.n (sawVec (10 * R) (tick d (f.port v s.2) s.1))) := by
  rw [offset, jump, frac_gsmul, Net.chart, mul_smul]

lemma perm_fst (v s) :
    (perm f d v s).1 = slot d R (f.port v s.2) s.1 := rfl

@[simp] lemma perm_snd (v s) : (perm f d v s).2 = s.2 := rfl

lemma perm_u (v s) :
    (perm f d v s).1.u =
      s.1.u + (w.handle v s.2)⁻¹ • reduce e.n (jump f d v s) := by
  rw [jump, reduce_gsmul, ← mul_smul]
  have h : (w.handle v s.2)⁻¹ * glCast e.Z (f.F v s.2) = (f.port v s.2)⁻¹ := by
    simp [Net.port]
  rw [h]
  rfl

@[simp] lemma perm_jump (v s) :
    jump f d v (perm f d v s) = jump f d v s := rfl

@[simp] lemma dress_perm (v) : (dress f d v).perm = perm f d v := rfl

@[simp] lemma dress_aff (v s) : (dress f d v).aff s = AGL.shift (offset f d v s) := rfl

variable {m : e.Machine ℂ} (hm : f.Local m)

def Safe (m : e.Machine ℂ) (a : e.Inst) (t : e.Sector) : Prop :=
  MatchAt (dress f d a.dst) (dress f d a.src)
    (m.op a) ((m.nudge (w.P false) d).op a) t

lemma write (m : e.Machine ℂ) (t) : Safe f d m .write t := by
  unfold Safe
  rw [Machine.op, Machine.op]
  refine match_routed rfl ?_
  apply point_ext; intro z μ
  simp only [Inst.dst, Inst.src, dress_aff, Equiv.Perm.one_apply,
    ← mulVec_mulVec, reg_point, write_point, AGL.act_shift]
  rw [add_right_comm]
  rfl

include hm

lemma step (v i t) : Safe f d m (.step v i) t := by
  intro s
  simp only [Inst.src, Inst.dst, dress_aff, dress_perm, f.blk_step hm,
    f.blk_step (hm.nudge _ _), perm_snd, perm_fst]
  by_cases hu : f.U v i s.2 t.2 = 0
  · simp [hu]
  have hp := f.port_eq hu
  simp only [hp, Equiv.apply_eq_iff_eq]
  split
  case isFalse => simp
  rename_i hst
  rw [Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (_ • ·)
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, reg_point, register_point, AGL.act_shift, mulVec_add,
    ← gsmul]
  rw [offset_eq, offset_eq, hst, hp, Net.hop, mul_smul, mul_smul]
  simp

lemma perm_position (v s) :
    m.position v (perm f d v s) = m.position v s + reduce e.n (jump f d v s) := by
  simp only [Machine.position, hm.handle, perm_u, perm_snd, ← gsmul,
    smul_add, smul_inv_smul]

lemma scan_at (b i t)
    (he : ((m.position true (perm f d true t) m.r).val : ℤ) =
      (m.position true t m.r).val + jump f d true t m.r) :
    Safe f d m (.scan b i) t := by
  let πt := perm f d true t
  have hc : m.scanCarry b i πt = m.scanCarry b i t + jump f d true t m.r := by
    have hx : ((m.position true πt m.r).val : ℂ) =
        ((m.position true t m.r).val : ℂ) + jump f d true t m.r := by
      exact_mod_cast he
    rw [Machine.scanCarry, Machine.scanCarry, hx,
        show πt.1.guess = t.1.guess from rfl]
    abel
  have hr (x : e.B → ℂ) : (w.P true • x) m.r = x m.r := by
    rw [hm.r]; exact f.valid.reader x
  have hd : (e.n : ℂ) * offset f d true t m.r = -(jump f d true t m.r : ℂ) := by
    rw [offset, Pi.neg_apply, hr, mul_neg, cast_mul_frac]
  unfold Safe
  rw [Machine.op, Machine.op]
  refine match_routed rfl ?_
  change reg (AGL.shift (offset f d true t)) * m.scanMat b i t =
    m.scanMat b i πt * reg (AGL.shift (offset f d true t))
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, reg_point, Machine.scan_point, AGL.act_shift]
  rw [Pi.add_apply, mul_add, hd, hc]
  rw [add_add_add_comm _ (- _), neg_add_cancel, add_zero]

lemma scan (b i) :
    Mostly (exp (-R)) (Safe f d m (.scan b i)) := by
  have hv := mostly_val (perm f d true)
    (fun t => m.position true t m.r)
    (fun t => jump f d true t m.r)
    (fun t => congrFun (perm_position f d hm true t) m.r)
    (by simp)
    (δ := exp (-8 * R))
    (fun t => by simpa only [norm_frac] using bound_jump f d true t m.r)
  exact (hv.imp (scan_at f d hm b i)).mono (Real.exp_le_exp.mpr (by linarith [f.range_one]))

lemma pulse_tick (b t) :
    tick d (f.port false t.2) (m.pulsePerm b t).1 =
      tick d (f.port false t.2) t.1 +
      reduce e.n ((f.F false t.2)⁻¹ • signed b (d t.1.tag)) := by
  rw [tick, tick, Machine.pulsePerm_S, Machine.pulsePerm_tag, hm.handle,
    add_mulVec, smul_add, reduce_gsmul, reduce_signed, map_inv]
  rw [add_right_inj]
  rw [Net.port, mul_smul]
  cases b <;> simp only [signed_false, signed_true, neg_mulVec, ← gsmul, smul_neg, smul_inv_smul]

lemma pulse_at (b t)
    (he : jump f d false (m.pulsePerm b t) = jump f d false t + signed b (d t.1.tag)) :
    Safe f d m (.pulse b) t := by
  unfold Safe
  rw [Machine.op, Machine.op]
  simp only [Inst.src, Inst.dst]
  refine match_routed ?_ ?_
  · simp only [dress_perm]
    refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
    · rw [Machine.pulsePerm_u, perm_u, perm_u, he, Machine.pulsePerm_u]
      simp only [Machine.nudge, perm_snd, Machine.pulsePerm_j,
        show (perm f d false t).1.tag = t.1.tag from rfl, hm.handle, reduce_add, reduce_signed,
        ← gsmul, smul_add, smul_signed, signed_add]
      abel
    · rw [Machine.pulsePerm_S]
      change (m.pulsePerm b t).1.S = _
      rw [Machine.pulsePerm_S]
      rfl
  · apply point_ext
    intro z μ
    simp only [dress_aff, dress_perm, ← mulVec_mulVec, reg_point, shift_point, AGL.act_shift,
      Machine.nudge, show (perm f d false t).1.tag = t.1.tag from rfl]
    rw [offset, he, frac_add, frac_signed, smul_add, smul_signed, offset]
    apply congrArg (fun z => point z μ)
    cases b <;> simp only [signed_false, signed_true] <;> abel

lemma pulse (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) (b) :
    Mostly (exp (-R)) (Safe f d m (.pulse b)) := by
  have logb := f.log_le
  have hr := f.range_one
  refine Mostly.mono (Mostly.imp (mostly_sawVec (r := 10 * R) (by linarith)
    (s := -50 * R) (m.pulsePerm b)
    (fun t => tick d (f.port false t.2) t.1)
    (fun t => (f.F false t.2)⁻¹ • signed b (d t.1.tag))
    (fun t => pulse_tick f d hm b t)
    (fun t => rfl)
    ?_) ?_) (Real.exp_le_exp.mpr (by linarith))
  · intro t
    rw [frac_gsmul, frac_signed]
    exact (((hd _).signed b).gsmul (f.bounded false t.2).inv.complex).mono (by linarith)
  · intro t ht
    apply pulse_at f d hm
    rw [jump, ht, Machine.pulsePerm_j, smul_add, smul_inv_smul]
    rfl

lemma safe (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) (a : e.Inst) :
    Mostly (exp (-R)) (Safe f d m a) := by
  cases a with
  | step v i => exact mostly_all (by positivity) (step f d hm v i)
  | scan b i => exact scan f d hm b i
  | write => exact mostly_all (by positivity) (write f d m)
  | pulse b => exact pulse f d hm hd b

end ClockShift

lemma lowRank_of_match {K : Type} [Field K] {A B : e.FullMat K} {g h : e.Gauge K} {δ : ℝ}
    (hm : Mostly δ (MatchAt g h A B)) :
    LowRank (δ * Fintype.card e.Full) (twist g h A - B) := by
  obtain ⟨s, hs, hm⟩ := hm
  let bad : Finset e.Full := (s.map h.perm.toEmbedding) ×ˢ Finset.univ
  refine (LowRank.of_cols (· ∈ bad) ?_).mono ?_
  · rintro ⟨i, u⟩ ⟨j, v⟩ hj
    obtain ⟨t, rfl⟩ := h.perm.surjective j
    have ht : t ∉ s := fun ht => hj (Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, Finset.mem_univ _⟩)
    exact sub_eq_zero.mpr (congrFun (congrFun ((hm t ht).twist_eq i) u) v)
  · rw [Fintype.card_coe, Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    unfold bad
    rw [Finset.card_product, Finset.card_map, Finset.card_univ, Nat.cast_mul]
    gcongr

/-- A two-sided bound on the affine changes in a gauge. -/
structure Gauge.Tame {K : Type} [NormedField K] (g : e.Gauge K) (r : ℝ) : Prop where
  linear (s) : GLBound r (g.aff s).lin
  offset (s) : VecSmall r (g.aff s).offset
  offsetInv (s) : VecSmall r (g.aff s)⁻¹.offset

namespace Gauge.Tame
variable {K : Type} [NormedField K] {g h : e.Gauge K} {r q : ℝ}

lemma mono (hg : g.Tame r) (hrq : r ≤ q) : g.Tame q where
  linear s := (hg.linear s).mono hrq
  offset s := (hg.offset s).mono hrq
  offsetInv s := (hg.offsetInv s).mono hrq

lemma inv (hg : g.Tame r) : g⁻¹.Tame r where
  linear s := (hg.linear _).inv
  offset s := hg.offsetInv _
  offsetInv s := by rw [Gauge.aff_inv, inv_inv]; exact hg.offset _

lemma of_linear (D : e.Sector → GL e.B K) (hb : ∀ s, GLBound r (D s))
    (ha : ∀ s, g.aff s = AGL.linear (D s)) : g.Tame r where
  linear s := by rw [ha]; exact hb s
  offset s := by rw [ha]; exact VecSmall.zero
  offsetInv s := by rw [ha, ← _root_.map_inv]; exact VecSmall.zero

lemma one : (1 : e.Gauge K).Tame 0 :=
  of_linear (fun _ => 1) (fun _ => GLBound.one) (fun _ => rfl)

lemma of_shift (hr : 0 ≤ r) (x : e.Sector → e.B → K) (hb : ∀ s, VecSmall r (x s))
    (ha : ∀ s, g.aff s = AGL.shift (x s)) : g.Tame r where
  linear s := by rw [ha]; exact GLBound.one.mono hr
  offset s := by rw [ha]; exact hb s
  offsetInv s := by rw [ha, ← AGL.shift_neg]; exact (hb s).neg

lemma mul (hg : g.Tame r) (hh : h.Tame q) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    (g*h).Tame (r + q + 2 * e.s) := by
  have logb := e.log_cardB
  have hs := e.one_le_s
  constructor
  · intro i
    exact ((hg.linear _).mul (hh.linear _)).mono (by linarith)
  · intro i
    exact (((hh.offset i).gsmul (hg.linear _)).add (hg.offset _)).mono (by
      rw [← max_add_add_right, max_le_iff]
      constructor <;> linarith)
  · intro i
    rw [Gauge.aff_mul, _root_.mul_inv_rev]
    exact (((hg.offsetInv _).gsmul (hh.linear _).inv).add (hh.offsetInv _)).mono (by
      rw [← max_add_add_right, max_le_iff]
      constructor <;> linarith)

end Gauge.Tame

/-- The clock argument. An exact change of samples costs very little rank
and a small gauge change on localized moves. -/
lemma tiny_nudge {m} {f : Net w R} (hm : f.Local m)
    {d} (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) :
    ∃ g : e.Dress ℂ, (∀ v, (g v).Tame 0) ∧
      ∀ a, LowRank (exp (-R) * Fintype.card e.Full)
        (worn g m.op a - (m.nudge (w.P false) d).op a) :=
  ⟨ClockShift.dress f d,
    fun v => Gauge.Tame.of_shift le_rfl _ (ClockShift.bound_offset f d v) (fun _ => rfl),
    fun a => lowRank_of_match (ClockShift.safe f d hm hd a)⟩

/-! ## Flat coordinates (for terminal play)

With localized moves and a given lift of each sample label, make a
different change of gauge using the net. Move blocks become scalar,
and the remaining blocks are described using frames, carries,
guesses, and the sum points.
-/

/-- A lift for every label. -/
structure Lifts (m : e.Machine ℂ) (R : ℝ) where
  x : e.SampleIdx → e.B → ℤ
  lifts : ∀ i, reduce e.n (x i) = m.tagLabel i
  bounded : ∀ i, VecSmall R (frac e.n (x i))

def Lifts.point {m : e.Machine ℂ} (l : Lifts m R) (P : GL e.B ℂ)
    (i : e.SampleIdx) : e.B → ℂ :=
  SumPoint P e.n (m.η i) (l.x i)

/-- Dependence of a flat pulse on the sum point. -/
def Tile.addend {r} (t : e.Tile r) (b : Bool) (W : e.B → ℂ) : e.B → ℂ :=
  (glCast ℂ t.frame)⁻¹ • signed b W + fun i => (t.carry i : ℂ)

/-- A finite palette of blocks after passing to the flat gauge. -/
def flatBlock (m : e.Machine ℂ) (P : GL e.B ℂ) {r} (t : e.Tile r) (W : e.B → ℂ) :
    e.Inst → Matrix e.MonIdx e.MonIdx ℂ
  | .step .. => 1
  | .write => writeMat ((P * glCast ℂ t.frame)⁻¹.val * m.ctl.pen)
  | .pulse b => shiftMat (t.addend b W)
  | .scan b a => readMat (m.scanM b a * (glCast ℂ t.frame).val)
      ((e.n * ((t.carry m.r : ℂ) - t.guess.val)) • m.ctl.speed b a)

namespace Net
variable (f : Net w R)

def liftPort (v : Bool) (s : e.Sector) : e.B → ℤ :=
  vals (f.port v s.2 • s.1.u)

/-- Gauge to flat coordinates. -/
def flat : e.Dress ℂ :=
  fun v => ⟨1, fun s => ⟨(f.chart v s.2)⁻¹, frac e.n (f.liftPort v s)⟩⟩

lemma act_flat (v s z) :
    ((f.flat v).aff s).act z = (f.chart v s.2)⁻¹ • z + frac e.n (f.liftPort v s) := rfl

lemma tame_flat (v) : (f.flat v).Tame (5 * R) := by
  have hr := f.range_one
  constructor
  · exact fun s => (f.bound_chart v s.2).inv.mono (by linarith)
  · exact fun _ => (vals_bound _).mono (by linarith)
  · intro s
    rw [AGL.offset_inv]
    exact ((vals_bound _).gsmul (f.bound_chart v s.2).inv.inv).neg.mono (by
      linarith [f.log_le])

lemma flat_worn (m : e.Machine ℂ) (a s t) :
    blk (worn f.flat m.op a) s t =
      reg ((f.flat a.dst).aff s) * blk (m.op a) s t * reg ((f.flat a.src).aff t)⁻¹ :=
  blk_twist (f.flat a.dst) (f.flat a.src) (m.op a) s t

lemma flat_eq (m : e.Machine ℂ) (a s t) {B}
    (h : reg ((f.flat a.dst).aff s) * blk (m.op a) s t =
      B * reg ((f.flat a.src).aff t)) :
    blk (worn f.flat m.op a) s t = B := by
  rw [flat_worn, h, mul_assoc, ← _root_.map_mul]; simp

lemma carried (v j) {x : e.B → ℤ} (hx : VecSmall (6 * R) (frac e.n x))
    (g : e.Carry) :
    ∃ τ : e.Tile (7 * R), τ.frame = f.F v j ∧ τ.carry = excess e.n x ∧ τ.guess = g := by
  have hr := f.range_one
  refine ⟨⟨f.F v j, excess e.n x, g, (f.bounded v j).mono (by linarith),
      (excess_bound hx).mono ?_⟩, rfl, rfl, rfl⟩
  rw [max_eq_right (by linarith : 0 ≤ 6 * R)]
  linarith

lemma blank (v j) :
    ∃ τ : e.Tile (7 * R), τ.frame = f.F v j := by
  obtain ⟨τ, hτ, -⟩ := f.carried v j (x := 0) (by rw [frac_zero]; exact VecSmall.zero)
    (Classical.ofNonempty)
  exact ⟨τ, hτ⟩

variable {m : e.Machine ℂ} (l : Lifts m R)

def Colored (a : e.Inst) : Prop :=
  ∀ s t, blk (m.op a) s t ≠ 0 → s.1.tag = t.1.tag ∧
    ∃ (τ : e.Tile (7 * R)) (c : ℂ), blk (worn f.flat m.op a) s t =
      c • flatBlock m (w.P false) τ (l.point (w.P false) t.1.tag) a

lemma colored_write : f.Colored l .write := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = t := by by_contra hn; simp [hn] at h
  subst s
  obtain ⟨τ, hτ⟩ := f.blank false t.2
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, Equiv.Perm.one_apply, ite_eq_left rfl, flatBlock, hτ, one_smul]
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, write_point, reg_point, act_flat, smul_add, Inst.dst, Inst.src]
  rw [add_right_comm]
  rfl

variable (hm : f.Local m)
include hm

lemma colored_step (v i) : f.Colored l (.step v i) := by
  intro s t h
  rw [f.blk_step hm] at h
  have hst : s.1 = t.1 := by by_contra hn; simp [hn] at h
  have hu : f.U v i s.2 t.2 ≠ 0 := by intro hn; simp [hn] at h
  obtain ⟨τ, -⟩ := f.blank v t.2
  refine ⟨by rw [hst], τ, f.U v i s.2 t.2, ?_⟩
  apply f.flat_eq
  rw [f.blk_step hm, ite_eq_left hst, flatBlock, Matrix.mul_smul, Matrix.smul_mul, one_mul]
  apply congrArg (f.U v i s.2 t.2 • ·)
  apply point_ext; intro z μ
  rw [← mulVec_mulVec, register_point, reg_point, reg_point, act_flat, act_flat, Inst.dst,
    Inst.src, ← gsmul, hop, mul_smul, inv_smul_smul, liftPort, liftPort, f.port_eq hu, hst]

lemma colored_scan (b a) : f.Colored l (.scan b a) := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = t := by by_contra hn; simp [hn] at h
  subst s
  let x := f.F true t.2 • f.liftPort true t
  have hx : VecSmall (6 * R) (frac e.n x) := by
    unfold x
    rw [frac_gsmul]
    exact ((vals_bound _).gsmul (f.bounded true t.2).complex).mono (by
      linarith [f.log_le, f.range_one])
  have hx' : reduce e.n x = m.position true t := by
    unfold x
    rw [reduce_gsmul, liftPort, reduce_vals, port, mul_smul, smul_inv_smul,
      Machine.position, hm.handle]
    rfl
  obtain ⟨τ, hτ, hc, hg⟩ := f.carried true t.2 hx (t.1.guess b a)
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, Equiv.Perm.one_apply, ite_eq_left rfl, flatBlock, hτ, hc, hg, one_smul]
  apply point_ext; intro z μ
  have hr (y : e.B → ℂ) : (w.P true • y) m.r = y m.r := by
    rw [hm.r]; exact f.valid.reader y
  have hz : glCast ℂ (f.F true t.2) • (((f.flat true).aff t).act z) =
      SumPoint (w.P true) e.n z x := by
    unfold x
    rw [act_flat, chart, _root_.mul_inv_rev, mul_smul, smul_add, smul_inv_smul, sumPoint_def,
      frac_gsmul]
  rw [Inst.dst, Inst.src, ← mulVec_mulVec, ← mulVec_mulVec, Machine.scan_point, reg_point,
    reg_point, read_point, ← mulVec_mulVec, ← gsmul, hz, Machine.scanM_mulVec,
    scan_read m b a hr hx', mul_add, add_smul]

lemma colored_pulse (b) : f.Colored l (.pulse b) := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = m.pulsePerm b t := by by_contra hn; simp [hn] at h
  subst s
  let x := f.liftPort false t + (f.F false t.2)⁻¹ • signed b (l.x t.1.tag)
  have hx : VecSmall (6 * R) (frac e.n x) := by
    unfold x
    rw [frac_add, frac_gsmul, frac_signed]
    exact ((vals_bound _).add (((l.bounded _).signed b).gsmul (f.bounded false t.2).inv.complex)).mono
      (by
        rw [← max_add_add_right]
        apply max_le <;> linarith [f.log_le, f.range_one])
  have hx' : f.liftPort false (m.pulsePerm b t) = vals (reduce e.n x) := by
    unfold x
    rw [reduce_add, reduce_gsmul, reduce_signed, l.lifts, map_inv,
      liftPort, liftPort, reduce_vals, Machine.pulsePerm_j, Machine.pulsePerm_u, hm.handle,
      smul_add, smul_signed, ← gsmul]
    rw [port, mul_smul, mul_smul, smul_inv_smul, smul_signed]
  obtain ⟨τ, hτ, hc, -⟩ := f.carried false t.2 hx (Classical.ofNonempty)
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, ite_eq_left rfl, flatBlock, one_smul]
  have he : (fun i => (τ.carry i : ℂ)) =
      frac e.n (f.liftPort false (m.pulsePerm b t)) - frac e.n x := by
    rw [hx', hc]
    exact funext (cast_excess x)
  apply point_ext; intro z μ
  rw [← mulVec_mulVec, ← mulVec_mulVec, shift_point, reg_point, reg_point, shift_point,
    Inst.dst, Inst.src, act_flat, act_flat, Machine.pulsePerm_j, Tile.addend, hτ, he]
  apply congrArg (fun z => point z μ)
  unfold x
  simp only [chart, Lifts.point, sumPoint_def, frac_add, frac_gsmul, frac_signed,
    signed_add, smul_add, smul_signed, _root_.mul_inv_rev, map_inv, mul_smul]
  abel

lemma flat_colored (a s t) (h : blk (worn f.flat m.op a) s t ≠ 0) :
    s.1.tag = t.1.tag ∧
    ∃ (τ : e.Tile (7 * R)) (c : ℂ), blk (worn f.flat m.op a) s t =
      c • flatBlock m (w.P false) τ (l.point (w.P false) t.1.tag) a := by
  have h0 : blk (m.op a) s t ≠ 0 := fun he => h (by rw [flat_worn, he, mul_zero, zero_mul])
  suffices f.Colored l a from this s t h0
  cases a with
  | write => exact f.colored_write l
  | step v i => exact f.colored_step l hm v i
  | scan b a => exact f.colored_scan l hm b a
  | pulse b => exact f.colored_pulse l hm b

end Net
end OAI.NumberTheory.Transcendence.Mobile.Layout
