module

public import OAI.NumberTheory.Transcendence.Mobile.Clock
public import OAI.NumberTheory.Transcendence.Compiler.Actions

/-!
# Ideal execution

In this file we execute the entire mobile recipe on the nose with
ideal path transportation. Read speeds are dialed by an inverse to
the system of transported readers. We work sector-by-sector with
correct guesses, using play of evaluation vectors. The result is
in the format needed to give demonstrations in the compiler, up
to endpoint projections for degree purposes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)

section Play
variable {S U V W : Type} [Fintype U] [Fintype V]

/-- Play in forward convention. -/
def Sends (A : Matrix (S × V) (S × U) ℂ) (s : S) (x : U → ℂ) (t : S) (y : V → ℂ) : Prop :=
  Plays Aᵀ s x t y

namespace Sends

variable {A : Matrix (S × V) (S × U) ℂ} {s t : S} {x : U → ℂ} {y : V → ℂ}

lemma one [DecidableEq (S × U)] (s : S) (x : U → ℂ) : Sends 1 s x s x := by
  rw [Sends, transpose_one]
  exact Plays.one _ _

lemma then_mul [Fintype S] (h : Sends A s x t y)
    {B : Matrix (S × W) (S × V) ℂ} {u z} (h' : Sends B t y u z) :
    Sends (B * A) s x u z := by
  rw [Sends, transpose_mul]
  exact Plays.mul h h'

variable [DecidableEq S]

omit [Fintype V]

lemma iff_blk :
    Sends A s x t y ↔ ∀ i, blk A i s *ᵥ x = if i = t then y else 0 := by
  constructor
  · intro h i
    funext j
    have e := Plays.coeff h i j
    by_cases hi : t = i
    · subst t; simpa [mulVec, dotProduct, blk_apply, mul_comm] using e
    · simpa [mulVec, dotProduct, blk_apply, mul_comm, hi, Ne.symm hi] using e
  · intro h i j
    have e := congrFun (h i) j
    by_cases hi : t = i
    · subst t; simpa [mulVec, dotProduct, blk_apply, mul_comm] using e
    · simpa [mulVec, dotProduct, blk_apply, mul_comm, hi, Ne.symm hi] using e

lemma route (p : Equiv.Perm S) (B : S → Matrix V U ℂ) (h : B s *ᵥ x = y) :
    Sends (routed p B) s x (p s) y := by
  rw [iff_blk]
  intro i
  rw [blk_routed]
  split
  · exact h
  · simp

end Sends
end Play

variable {e : Layout}

lemma sends_gauge (g : e.Gauge ℂ) (s z μ) :
    Sends g.mat s (point z μ) (g.perm s) (point ((g.aff s).act z) μ) :=
  Sends.route g.perm (fun s => reg (g.aff s)) (reg_point ..)

/-- Ideal paths. -/
structure Paths (w : e.WorldData) where
  T : e.B → GL e.B ℤ
  p : e.B → Equiv.Perm e.J
  L : Matrix e.B e.B ℂ
  bound_T : ∀ a, GLBound e.s (T a)
  bound_L : MatSmall e.s L
  reads_ok : L * reads w.r T = 1
  transport (a j) : w.handle true (p a j) = glCast e.Z (T a) * w.handle false j
  valid : w.Valid

namespace Paths
variable {w : e.WorldData} (f : Paths w)

def move : Bool → e.B → e.MoveMat ℂ
  | false, a => w.ideal false (f.T a) (f.p a)
  | true, a => w.ideal true (f.T a)⁻¹ (f.p a).symm

def Simulated (u : w.Param → ℂ) : Prop :=
  ∀ v a, Near (e.moveRank e.B e.J) (-e.goodPrec) (w.atPlace refHom u v a) (f.move v a)

lemma exists_simulated (hw : w.Valid) {u} (h : w.GoodAt u) :
    ∃ f : Paths w, f.Simulated u := by
  obtain ⟨T, p, bt, ⟨L, bl, hl⟩, ht, ho, hr⟩ := h
  refine ⟨⟨T, p, L, bt, bl, hl, ht, hw⟩, ?_⟩
  rintro (_ | _) a
  · exact ho a
  · exact hr a

/-- de Rham transport. -/
def Tdr (a : e.B) := w.action false (f.T a)

/-- Corresponding sector permutation. -/
def perm (a : e.B) : Equiv.Perm e.Sector :=
  Equiv.prodCongr (Equiv.refl _) (f.p a)

lemma copied_ideal (v) (T : GL e.B ℤ) (p : Equiv.Perm e.J) :
    copied (w.ideal v T p) =
      routed (Equiv.prodCongr (Equiv.refl e.Slot) p)
        (fun _ => registerMat e (w.action v T).val) := by
  ext ⟨⟨s,i⟩,u⟩ ⟨⟨t,j⟩,x⟩
  by_cases h : s = t <;> simp [copied, World.ideal, routed, h]

variable (M : Matrix e.B e.B ℂ)

def memoryGain : Bool → Matrix e.Memory e.B ℂ
  | false => Matrix.fromRows M (-1)
  | true => Matrix.fromRows (-M) 0

/-- Specify the controls, using only M and the ideal paths. -/
def dial : e.Control ℂ where
  speed b a i := (memoryGain M b * f.L) i a / e.n
  pen := (w.P false).val

lemma bound_speed {r} (hr : 0 ≤ r) (hm : MatSmall r M) (b a) :
    VecSmall (r + 2 * e.s) ((f.dial M).speed b a) := by
  have hmem : MatSmall r (memoryGain M b) := by
    cases b
    · rintro (i | i)
      · exact hm i
      · exact (MatSmall.one.neg.mono hr) i
    · rintro (i | i)
      · exact hm.neg i
      · exact MatSmall.zero i
  have hp : MatSmall (r + 2 * e.s) (memoryGain M b * f.L) :=
    (hmem.mul f.bound_L).mono (by linarith [e.log_cardB])
  intro i
  rw [dial, norm_div, Complex.norm_natCast]
  exact le_trans (div_le_self (norm_nonneg _) (by exact_mod_cast NeZero.one_le ..)) (hp i a)

/-- Reading a transported vector, contribution of a scan. -/
def gain (b : Bool) (Z : e.B → ℂ) (a : e.B) : e.Memory → ℂ :=
  ((e.n : ℂ) * (glCast ℂ (f.T a) • Z) w.r) • (f.dial M).speed b a

lemma sum_gain (b Z) : ∑ a, f.gain M b Z a = memoryGain M b *ᵥ Z := by
  have h := show (memoryGain M b * f.L) *ᵥ (reads w.r f.T *ᵥ Z) = memoryGain M b *ᵥ Z by
    rw [mulVec_mulVec, Matrix.mul_assoc, f.reads_ok, Matrix.mul_one]
  rw [← h]
  funext i
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change ((e.n : ℂ) * (reads w.r f.T *ᵥ Z) a) * ((memoryGain M b * f.L) i a / e.n) =
    (memoryGain M b * f.L) i a * (reads w.r f.T *ᵥ Z) a
  have hn : (e.n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne e.n
  rw [mul_comm (e.n : ℂ), mul_assoc, mul_div_cancel₀ _ hn, mul_comm]

structure Ideal (m : e.Machine ℂ) : Prop where
  handle : m.handle = w.handle
  r : m.r = w.r
  move : m.move = f.move
  ctl : m.ctl = f.dial M

/-- The sweep at sector `s` will use the indicated lift and correct guesses. -/
structure Correct (m : e.Machine ℂ) (s : e.Sector) (b : Bool) (x : e.B → ℤ) : Prop where
  lift : reduce e.n x = m.position false s
  guess (a) : (s.1.guess b a).val = excess e.n (f.T a • x) w.r

namespace Ideal
variable {f M} {m : e.Machine ℂ} (hi : f.Ideal M m)
include hi

lemma sends_out (a s z μ) :
    Sends (m.op (.step false a)) s (point z μ)
      (f.perm a s) (point (f.Tdr a • z) μ) := by
  rw [Machine.op, hi.move, Paths.move, copied_ideal]
  exact Sends.route _ _ (register_point ..)

lemma sends_return (a s z μ) :
    Sends (m.op (.step true a)) (f.perm a s) (point (f.Tdr a • z) μ)
      s (point z μ) := by
  have h : w.action true (f.T a)⁻¹ = (f.Tdr a)⁻¹ := by
    simp [Tdr, World.action, mul_assoc]
  rw [Machine.op, hi.move, Paths.move, copied_ideal, h]
  generalize he : (f.perm a) s = t
  rw [← (f.perm a).symm_apply_apply s, he]
  apply Sends.route
  rw [register_point, ← gsmul, inv_smul_smul]

variable {s : e.Sector} {b : Bool} {x : e.B → ℤ}

lemma sends_scan (hc : f.Correct m s b x) (a z μ) :
    Sends (m.op (.scan b a)) (f.perm a s) (point (f.Tdr a • z) μ)
      (f.perm a s)
      (point (f.Tdr a • z) (μ + f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  rw [Machine.op]
  apply Sends.route
  have hx : reduce e.n (f.T a • x) = m.position true (f.perm a s) := by
    rw [reduce_gsmul, hc.lift, Machine.position, Machine.position, hi.handle]
    change glCast e.Z (f.T a) • (w.handle false s.2 • s.1.u) =
      w.handle true (f.p a s.2) • s.1.u
    rw [f.transport, mul_smul]
  have hp (y : e.B → ℂ) : (w.P (!false) • y) m.r = y m.r := by
    rw [hi.r]; exact f.valid.reader y
  rw [Machine.scan_point, scan_read m b a hp hx, hi.r,
    show (f.perm a s).1 = s.1 from rfl, hc.guess, sub_self, add_zero, Tdr,
    sumPoint_action, hi.ctl]
  rfl

lemma sends_scanList (hc : f.Correct m s b x) (a z μ) :
    Sends (m.run (scanList b a)) s (point z μ)
      s (point z (μ + f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  simp only [scanList, Machine.run_cons, Machine.run_nil, mul_one]
  exact ((hi.sends_out a s z μ).then_mul (hi.sends_scan hc a z μ)).then_mul
    (hi.sends_return a s z _)

lemma sends_many (hc : f.Correct m s b x) (z μ) (l : List e.B) (hl : l.Nodup) :
    Sends (m.run (l.flatMap (scanList b))) s (point z μ)
      s (point z (μ + ∑ a ∈ l.toFinset, f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  induction l with
  | nil =>
    simp only [List.flatMap_nil, Machine.run_nil, List.toFinset_nil, Finset.sum_empty, add_zero]
    exact Sends.one _ _
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, Machine.run_append, List.toFinset_cons,
      Finset.sum_insert (by simpa), add_comm (f.gain M b _ a), ← add_assoc]
    exact (ih hl).then_mul (hi.sends_scanList hc a z _)

end Ideal

/-- Encoding of a sum point at an active sector with a chosen lift. -/
def place (w : e.WorldData) (x : e.B → ℤ) (Z : e.B → ℂ) : e.B → ℂ :=
  w.P false • (Z - frac e.n x)

lemma sumPoint_place (x Z) :
    SumPoint (w.P false) e.n (place w x Z) x = Z := by simp [sumPoint_def, place]

namespace Ideal
variable {f M} {m : e.Machine ℂ} (hi : f.Ideal M m)
  {s : e.Sector} {x : e.B → ℤ}
include hi

lemma sweep {b} (hc : f.Correct m s b x) (Z μ) :
    Sends (m.run (e.sweepList b)) s (point (place w x Z) μ)
      s (point (place w x Z) (μ + memoryGain M b *ᵥ Z)) := by
  simpa only [sweepList, Finset.toList_toFinset, sumPoint_place, sum_gain] using
    hi.sends_many hc (place w x Z) μ Finset.univ.toList (Finset.nodup_toList _)

lemma write (s x Z p q) :
    Sends (m.op .write) s (point (place w x Z) (Sum.elim p q))
      s (point (place w x (Z+q)) (Sum.elim p q)) := by
  rw [Machine.op, hi.ctl]
  apply Sends.route
  rw [write_point, Sum.elim_comp_inr]
  unfold place
  rw [add_sub_right_comm, smul_add]
  rfl


omit hi in
lemma pulse_pair (w : e.WorldData) (m : e.Machine ℂ) (s : e.Sector) (x y Z) :
    let t := m.pulsePerm false s
    let W := SumPoint (w.P false) e.n (m.η s.1.tag) y
    let z := place w x Z
    let z' := place w (x+y) (Z+W)
    (∀ μ, Sends (m.op (.pulse false)) s (point z μ) t (point z' μ)) ∧
    (∀ μ, Sends (m.op (.pulse true)) t (point z' μ) s (point z μ)) := by
  intro t W z z'
  have hz : z' = z + m.η s.1.tag := by
    unfold z z' W place
    simp only [sumPoint_def, frac_add, smul_sub, smul_add, smul_inv_smul]
    abel
  constructor
  · intro μ
    rw [Machine.op]
    apply Sends.route
    rw [shift_point, signed_false, hz]
  · intro μ
    have hst : m.pulsePerm true t = s := m.pulsePerm_cancel _
    rw [Machine.op]
    conv => arg 4; rw [← hst]
    apply Sends.route
    rw [shift_point, signed_true, show t.1.tag = s.1.tag from rfl, hz, add_neg_cancel_right]

lemma execution {y}
    (hc : f.Correct m s false x)
    (hc' : f.Correct m (m.pulsePerm false s) true (x+y))
    (v p q) :
    let W := SumPoint (w.P false) e.n (m.η s.1.tag) y
    Sends m.full s (point (place w x (-v)) (Sum.elim p q))
      s (point (place w x q) (Sum.elim (p - M *ᵥ W) v)) := by
  intro W
  let Z := -v + q
  have hw := hi.write s x (-v) p q
  have h1 := hi.sweep hc Z (Sum.elim p q)
  have e1 : Sum.elim p q + memoryGain M false *ᵥ Z = Sum.elim (p + M *ᵥ Z) v := by
    rw [memoryGain, fromRows_mulVec, neg_mulVec, one_mulVec, ← Sum.elim_add_add,
      show q + -Z = v by unfold Z; abel]
  rw [e1] at h1
  obtain ⟨hp, hp'⟩ := pulse_pair w m s x y Z
  have h2 := hi.sweep hc' (Z+W) (Sum.elim (p + M *ᵥ Z) v)
  have e2 : Sum.elim (p + M *ᵥ Z) v + memoryGain M true *ᵥ (Z+W) =
      Sum.elim (p - M *ᵥ W) v := by
    rw [memoryGain, fromRows_mulVec, neg_mulVec, zero_mulVec, mulVec_add M Z W,
      ← Sum.elim_add_add, add_zero]
    exact congrArg (fun u => Sum.elim u v) (by abel)
  rw [e2] at h2
  have hw' := hi.write s x Z (p - M *ᵥ W) v
  rw [show Z + v = q by unfold Z; abel] at hw'
  simp only [Machine.full, recipe, Machine.run_append, Machine.run_cons,
    Machine.run_nil, mul_one, mul_assoc]
  exact ((((hw.then_mul h1).then_mul (hp _)).then_mul h2).then_mul (hp' _)).then_mul hw'

end Ideal
end Paths

/-- Idle channels in the Compiler's interpolation witness. -/
abbrev Idle (e : Layout) := (e.B → e.Z) × e.Clock × e.J

abbrev Aux (e : Layout) := e.Idle × e.Guess

def form (tag : e.SampleIdx) (q : e.Aux) : e.Sector :=
  (⟨tag, q.1.1, q.1.2.1, q.2⟩, q.1.2.2)

def idle (s : e.Sector) : e.Idle := (s.1.u, s.1.S, s.2)

def aux (s : e.Sector) : e.Aux := (idle s, s.1.guess)

def sectorEquiv (e : Layout) : e.Sector ≃ e.SampleIdx × e.Aux where
  toFun s := (s.1.tag, aux s)
  invFun p := form p.1 p.2

@[simp] lemma form_tag (t : e.SampleIdx) (q) : (form t q).1.tag = t := rfl
@[simp] lemma aux_form (t : e.SampleIdx) (q) : aux (form t q) = q := rfl
@[simp] lemma form_aux (s : e.Sector) : form s.1.tag (aux s) = s := rfl

lemma sum_sector {X : Type} [AddCommMonoid X] (f : e.Sector → X) :
    ∑ s, f s = ∑ t : e.SampleIdx, ∑ q : e.Aux, f (form t q) := by
  rw [← Equiv.sum_comp e.sectorEquiv.symm f, Fintype.sum_prod_type]
  rfl

namespace Paths

/-- Lift for an endpoint position. -/
def posLift (w : e.WorldData) (i : e.Idle) : e.B → ℤ :=
  vals (w.handle false i.2.2 • i.1)

/-- The list of guesses that will work in both sweeps from the given sector. -/
def guesses {w : e.WorldData} (f : Paths w) (i : e.Idle) (y : e.B → ℤ)
    (hy : VecSmall e.s (frac e.n y)) :
    {g : e.Guess // ∀ b a, (g b a).val =
      excess e.n (f.T a • (if b then posLift w i + y else posLift w i)) w.r} := by
  let u (b : Bool) := if b then posLift w i + y else posLift w i
  suffices h : ∀ b a, ‖excess e.n (f.T a • u b) w.r‖ ≤ exp (5 * e.s) from
    ⟨fun b a => mkCarry e (h b a), fun _ _ => rfl⟩
  have hs := e.one_le_s
  intro b a
  have hp : VecSmall 0 (frac e.n (posLift w i)) := vals_bound _
  have hu : VecSmall ((e.s : ℝ) + 1) (frac e.n (u b)) := by
    cases b
    · exact hp.mono (by positivity)
    · unfold u; rw [ite_eq_left rfl, frac_add]
      exact (hp.add hy).mono (by rw [max_eq_right (by positivity : (0:ℝ) ≤ e.s)])
  have hv : VecSmall (4*e.s) (frac e.n (f.T a • u b)) := by
    rw [frac_gsmul]
    exact (hu.gsmul (f.bound_T a).complex).mono (by linarith [e.log_cardB])
  exact (excess_bound hv).mono (by rw [← max_add_add_right]; apply max_le <;> linarith) w.r

def output (w : e.WorldData) : e.Gauge ℂ where
  perm := 1
  aff s := ⟨(w.P false)⁻¹, frac e.n (posLift w (idle s))⟩

def encoder (w : e.WorldData) : e.Gauge ℂ where
  perm := 1
  aff s := ⟨-w.P false, -(w.P false • frac e.n (posLift w (idle s)))⟩

lemma act_output (w : e.WorldData) (s Z) :
    ((output w).aff s).act (place w (posLift w (idle s)) Z) = Z :=
  sumPoint_place (w := w) _ _

lemma act_encoder (w : e.WorldData) (s v) :
    ((encoder w).aff s).act v = place w (posLift w (idle s)) (-v) := by
  simp only [encoder, place, smul_sub, smul_neg, AGL.act, Units.val_neg, neg_mulVec]
  rfl

lemma output_tame {w : e.WorldData} (hw : w.Valid) : (output w).Tame (5 * e.s) := by
  have h := (hw.P_bound false).inv
  have hs := e.one_le_s
  constructor
  · exact fun _ => h.mono (by linarith)
  · exact fun _ => (vals_bound _).mono (by positivity)
  · intro s; rw [AGL.offset_inv]
    exact ((vals_bound _).gsmul h.inv).neg.mono (by linarith [e.log_cardB])

lemma encoder_tame {w : e.WorldData} (hw : w.Valid) : (encoder w).Tame (5 * e.s) := by
  have h := hw.P_bound false
  have hs := e.one_le_s
  have hn : GLBound e.s (-w.P false) := by
    constructor
    · exact h.mat.neg
    · rw [_root_.inv_neg]
      exact h.inv.mat.neg
  have hv (s : e.Sector) : VecSmall (2 * e.s) ((encoder w).aff s).offset :=
    ((vals_bound _).gsmul h).neg.mono (by linarith [e.log_cardB])
  constructor
  · exact fun _ => hn.mono (by linarith)
  · exact fun s => (hv s).mono (by linarith)
  · intro s; rw [AGL.offset_inv]
    exact ((hv s).gsmul hn.inv).neg.mono (by linarith [e.log_cardB])

variable {w : e.WorldData} {m : e.Machine ℂ} (f : Paths w)

def pick (l : Lifts m e.s) : (e.Idle × e.SampleIdx) ↪ e.Sector where
  toFun u := form u.2 (u.1, (f.guesses u.1 (l.x u.2) (l.bounded u.2)).val)
  inj' _ _ h := Prod.ext (congrArg idle h) (congrArg (fun s : e.Sector => s.1.tag) h)

lemma pick_tag (l : Lifts m e.s) (i t) : (f.pick l (i,t)).1.tag = t := rfl

variable {f} {M : Matrix e.B e.B ℂ}

lemma Ideal.sends (hi : f.Ideal M m) (l : Lifts m e.s) (i t v p q) :
    let s := f.pick l (i,t)
    Sends (twist (output w) (encoder w)⁻¹ m.full)
      s (point v (Sum.elim p q))
      s (point q (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)) := by
  intro s
  let x := posLift w i
  have hx : reduce e.n x = m.position false s := by
    rw [Machine.position, hi.handle]
    exact reduce_vals _
  have hg := (f.guesses i (l.x t) (l.bounded t)).property
  have hc : f.Correct m s false x := ⟨hx, hg false⟩
  have hc' : f.Correct m (m.pulsePerm false s) true (x + l.x t) := by
    refine ⟨?_, hg true⟩
    rw [Machine.position_pulsePerm, reduce_add, hx, l.lifts]
    rfl
  have he := sends_gauge (encoder w) s v (Sum.elim p q)
  rw [act_encoder] at he
  have ho := sends_gauge (output w) s (place w (posLift w (idle s)) q)
    (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)
  rw [act_output] at ho
  rw [twist, inv_inv, mul_assoc]
  exact (he.then_mul (hi.execution hc hc' v p q)).then_mul ho

end Paths

/-! ## Mixing and masking samples

We may use only a subset of samples as the output of an amplification step.
It is convenient to zero the columns outside that subset.
-/

def mask (T : Finset e.SampleIdx) : e.FullMat ℂ :=
  diagonal (fun i => if i.1.1.tag ∈ T then 1 else 0)

lemma mul_mask (A : e.FullMat ℂ) (T : Finset e.SampleIdx) (i j) :
    (A * mask T) i j = if j.1.1.tag ∈ T then A i j else 0 := by
  simp [mask, mul_ite]

lemma mask_univ : mask (Finset.univ : Finset e.SampleIdx) = 1 := by
  ext; simp [mask, diagonal_apply, Matrix.one_apply]

lemma mask_bound (T : Finset e.SampleIdx) : MatSmall 0 (mask T) := by
  apply MatSmall.diagonal; intro i
  split <;> simp

lemma blk_mask (T : Finset e.SampleIdx) (A : e.FullMat ℂ) (i j) :
    blk (A * mask T) i j = if j.1.tag ∈ T then blk A i j else 0 := by
  ext
  rw [blk_apply, mul_mask]
  split <;> rfl

lemma Paths.Ideal.sends_mask {w : e.WorldData} {f : Paths w} {M m}
    (hi : f.Ideal M m) (l : Lifts m e.s) {T : Finset e.SampleIdx} (i) {t} (ht : t ∈ T) (v p q) :
    let s := f.pick l (i,t)
    Sends (twist (Paths.output w) (Paths.encoder w)⁻¹ (m.full * mask T))
      s (point v (Sum.elim p q))
      s (point q (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)) := by
  intro s
  rw [Sends.iff_blk]
  intro j
  have h := Sends.iff_blk.mp (hi.sends l i t v p q) j
  have hb (A) : blk (twist (Paths.output w) (Paths.encoder w)⁻¹ A) j s =
      reg ((Paths.output w).aff j) * blk A j s * reg ((Paths.encoder w)⁻¹.aff s)⁻¹ :=
    blk_twist (Paths.output w) (Paths.encoder w)⁻¹ A j s
  rw [hb, blk_mask, ite_eq_left (show s.1.tag ∈ T from ht), ← hb]
  exact h

section Mixer
open scoped Kronecker

def sampleMatrix (L : Matrix e.SampleIdx e.SampleIdx ℂ) :
    Matrix e.Sector e.Sector ℂ :=
  Matrix.of fun i j => if aux i = aux j then L i.1.tag j.1.tag else 0

def mixer (L : Matrix e.SampleIdx e.SampleIdx ℂ) : e.FullMat ℂ :=
  sampleMatrix L ⊗ₖ (1 : Matrix e.MonIdx e.MonIdx ℂ)

lemma mixer_bound {r} {L : Matrix e.SampleIdx e.SampleIdx ℂ}
    (h : MatSmall r L) : MatSmall r (mixer L) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [mixer, sampleMatrix, kroneckerMap_apply, of_apply, Matrix.one_apply]
  split
  · split
    · rw [mul_one]; exact h ..
    · simpa using (Real.exp_pos r).le
  · simpa using (Real.exp_pos r).le

variable (L R : Matrix e.SampleIdx e.SampleIdx ℂ) (A : e.FullMat ℂ)

lemma mixer_left (i j u v) :
    blk (mixer L * A) (form i u) (form j v) =
      ∑ k, L i k • blk A (form k u) (form j v) := by
  rw [blk_mul, sum_sector]
  simp only [mixer, blk_kronecker, sampleMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_eq_single u]
  · simp
  · intro q h
    simp [Ne.symm h]

lemma mixer_right (i j u v) :
    blk (A * mixer R) (form i u) (form j v) =
      ∑ k, R k j • blk A (form i u) (form k v) := by
  rw [blk_mul, sum_sector]
  simp only [mixer, blk_kronecker, sampleMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_eq_single v]
  · simp
  · intro q h
    simp [h]

end Mixer

end OAI.NumberTheory.Transcendence.Mobile.Layout
