module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.JetBound
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Matrix
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Dressing both sides of a station

In general payloads, the growth tests may not directly control the tape,
because they refer to physical coordinates.

For the good and terminal guarantees, we work with one station call at
a time. We apply localization twice against trivial stages, dressing
the call with two polynomial multipliers. This is done including its
memory.

On jets of length `m`, the dressed action with a correction on each side
has an exact rank bound for its difference from the original action in
flat coordinates. It also has expansions using monodromy hulls.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Jet

open Curves Curves.Kernel Metric
open Real (exp)

open Matrix MatrixApprox
open Path.Homotopic.Quotient
open scoped Matrix.Norms.Operator Kronecker

open Curves.Continuation (pathLen blockHull_conv)
open scoped Polynomial

variable {B : Base} {R r k b H : ℝ}
variable {q : ℕ} {u : ℕ → B.Loop} {t : Tape qbar}
variable {K ρ X N L Y : ℝ} {n d m h : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : Stage B I}

/-! ## Stage with memory -/

variable (J : Type) [Fintype J] [DecidableEq J]

def tensorID : GL I ℂ →* GL (I × J) ℂ where
  toFun a := a.kronecker 1
  map_one' := Units.ext one_kronecker_one
  map_mul' _ _ := Units.ext (kronMulOne ..)

lemma tensorID_bound {v : GL I ℂ} {c : ℝ} (h : BothLE c v) :
    BothLE c (tensorID J v) :=
  (h.kronecker BothLE.one).mono (mul_one _).le

def withMemory (s : Stage B I) : Stage B (I × J) :=
  ⟨fun p => tensorID J (s.mon p), fun p => tensorID J (s.chart p)⟩

lemma valid_withMemory (hs : s.Valid) : (withMemory J s).Valid := by
  refine ⟨fun p x q => ?_, fun p i j => (hs.analytic p i.1 j.1).mul analyticAt_const⟩
  simp [withMemory, hs.trans]

lemma admissible_tensorID {v : B.plane → GL I ℂ} (hv : Admissible v d) :
    Admissible (fun x => tensorID J (v x)) d := by
  rcases hv with rfl | ⟨⟨C,hC⟩,w,hw,ha⟩
  · exact Or.inl (funext fun _ => map_one _)
  · refine Or.inr ⟨⟨C, fun x => tensorID_bound _ (hC x)⟩, fun x p => tensorID J (w x p),
      fun x p => ?_, fun x p i j => (ha x p i.1 j.1).mul analyticAt_const⟩
    rw [← map_inv, ← map_mul]
    exact tensorID_bound _ (hw x p)

lemma tame_withMemory {v : B.plane → GL I ℂ} {a : ℝ} (hs : Tame s v d L a) :
    Tame (withMemory J s) (fun x => tensorID J (v x)) d L a := by
  refine ⟨valid_withMemory _ hs.toValid, admissible_tensorID _ hs.adm, ?_⟩
  intro x p hp
  change BothLE _ (tensorID J (v x) * tensorID J (s.chart p))
  rw [← map_mul]
  exact tensorID_bound _ (hs.paid hp)

/-! ## Chart jets and tracks -/


def chartJet (s : Stage B I) (m : ℕ) :=
  germJet m B.a (localMat s.directChart)

def dualJet (s : Stage B I) (m : ℕ) :=
  germJet m B.a (localMat s.directChart⁻¹)

lemma chartJet_trivial : chartJet (trivialStage B I) m = 1 :=
  germJet_one ..

lemma dualJet_trivial : dualJet (trivialStage B I) m = 1 :=
  germJet_one ..

namespace Ticket

variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
include τ

lemma chart_near (hs : s.Valid) :
    AnalyticOnNhd ℂ (localMat s.directChart) (closedBall B.a (exp (-k))) :=
  τ.analytic_near (hs.around τ.toJetGeometry)

lemma chart_self (hs : s.Valid) : AnalyticAt ℂ (localMat s.directChart) B.a :=
  τ.analytic_self (hs.around τ.toJetGeometry)

lemma chart_dual (hs : s.Valid) : chartJet s m * dualJet s m = 1 :=
  germJet_mul_inv m (τ.chart_self hs)

lemma dual_chart (hs : s.Valid) : dualJet s m * chartJet s m = 1 :=
  mul_eq_one_comm.mp (τ.chart_dual hs)

end Ticket

/-- Tracks here are monodromy actions along short loops. -/
def tracks (s : Stage B I) (r : ℝ) (n : ℕ) : Set (Matrix I I ℂ) :=
  {A | ∃ p, Short r n p ∧ A = (s.mon p).val}

lemma tracks_mono {n' : ℕ} (le : n ≤ n') : tracks s r n ⊆ tracks s r n' := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_, hp.mono_length le, rfl⟩


lemma tracks_mul {n' : ℕ} (hs : s.Valid) {A A' : Matrix I I ℂ}
    (h : A ∈ tracks s r n) (h' : A' ∈ tracks s r n') :
    A * A' ∈ tracks s r (n+n') := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨p',hp',rfl⟩ := h'
  rw [add_comm]
  exact ⟨_, hp'.trans hp, by rw [hs.mon_trans]; rfl⟩

open scoped Pointwise in
lemma tracks_pow (hs : s.Valid) (hb : InCore r B.anchor) (i : ℕ) :
    tracks s r n ^ i ⊆ tracks s r (i*n) := by
  induction i with
  | zero =>
    rw [pow_zero, zero_mul, Set.one_subset]
    exact ⟨_, Short.refl hb, by rw [hs.mon_refl]; rfl⟩
  | succ i ih =>
    rw [pow_succ, Nat.succ_mul]
    rintro _ ⟨A,h,A',h',rfl⟩
    exact tracks_mul hs (ih h) h'

/-! ## A polynomial multiplier and a correction on jets -/

structure Guard (I : Type) (m : ℕ) where
  Q : Matrix I I ℂ[X]
  fixup : Matrix (Fin m × I) (Fin m × I) ℂ

namespace Guard

def jet (G : Guard I m) (B : Base) := germJet m B.a (ev G.Q)


/-- Validity of guard for a given job. The stage `w` specifying
tracks will be `s` or `s'`, and the other stage trivial. -/
structure Valid (G : Guard I m) (_τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
    (s s' w : Stage B I) : Prop where
  degree (i j) : (G.Q i j).natDegree ≤ deg r h
  hull {x} {p : πpath B.anchor x} :
    Short r n p → HullApprox (tracks w r (pathLen k Y n)) m (4*X*m)
      ((s'.chart p)⁻¹.val * ev G.Q x * (s.chart p).val)
  blocks : BlockHull (tracks w r (⌈Y⌉₊ * pathLen k Y n)) (2*(k*m)) (4*X*m) G.fixup
  to_dual : G.fixup * dualJet s' m * G.jet B = dualJet s m
  to_chart : G.jet B * chartJet s m * G.fixup = chartJet s' m

end Guard

namespace Ticket

variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
include τ

lemma log_m : Real.log m ≤ (m:ℝ) :=
  Real.log_le_self (zero_le_one.trans τ.m1)

lemma guard_paid {G : Guard I m} {s' w : Stage B I} (hv : G.Valid τ s s' w) :
    Paid (3*(k*m)) G.fixup := by
  refine (Paid.of_op hv.blocks.norm_le).mono ?_
  rw [Fintype.card_fin]
  linarith only [τ.log_m, τ.km, τ.m1]


private lemma fixup {f : ℂ → Matrix I I ℂ} {T : Set (Matrix I I ℂ)}
    (ha : AnalyticOnNhd ℂ f (closedBall B.a (exp (-k))))
    (hb : ∀ z ∈ closedBall (B.a:ℂ) (exp (-k)), IsUnit (f z) ∧ HullApprox T m (4*X*m) (f z)⁻¹) :
    ∃ C, BlockHull T (2*(k*m)) (4*X*m) C ∧ C * germJet m B.a f = 1 := by
  have ai : AnalyticOnNhd ℂ (fun z => (f z)⁻¹) (closedBall B.a (exp (-k))) :=
    fun z hz => (ha z hz).op_inv (hb z hz).1
  refine ⟨_, (blockHull_conv τ.kpos.le le_rfl ai
    (fun z hz => (hb z (sphere_subset_closedBall hz)).2) m m).weaken ?_, ?_⟩
  · linarith only [τ.km, τ.m1]
  · have hz := mem_closedBall_self (x := (B.a:ℂ)) (Real.exp_nonneg (-k))
    rw [← germJet_mul m (ai _ hz) (ha _ hz), ← germJet_one m B.a]
    refine germJet_congr m ?_
    filter_upwards [closedBall_mem_nhds (B.a:ℂ) (Real.exp_pos (-k))] with z hz
    exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hb z hz).1)

omit τ in
lemma flatten_one (s s' : Stage B I) {x} (p : πpath B.anchor x) (A) :
    flatten s s' 1 p A = (s'.chart p)⁻¹.val * A * (s.chart p).val := by
  rw [flatten, inv_one, one_mul, twist_apply, inv_inv]


variable {s' w : Stage B I} {v v' : B.plane → GL I ℂ}

theorem guard [CarrierClaim] [KernelClaim] (ts : Tame s v d L (m/L)) (ts' : Tame s' v' d L (m/L))
    (hw : w.Valid) (hr : ∀ p, Short r (pathLen k Y n) p →
      ratio s s' 1 p ∈ tracks w r (pathLen k Y n)) :
    ∃ G : Guard I m, G.Valid τ s s' w := by
  have hs := ts.toValid
  have hs' := ts'.toValid
  obtain ⟨Λ⟩ := τ.packet
  obtain ⟨Q,mat⟩ := τ.license.obtain_match Λ ts ts'
    (BothLE.one.mono (Real.one_le_exp τ.growth0))
  let f := fun z => localMat s'.directChart⁻¹ z * ev Q z * localMat s.directChart z
  have af : AnalyticOnNhd ℂ f (closedBall B.a (exp (-k))) := fun z hz =>
    (((τ.chart_near hs' z hz).localMat_inv).op_mul
      (analyticAt_op_poly z Q)).op_mul (τ.chart_near hs z hz)
  have eq : germJet m B.a f = dualJet s' m * germJet m B.a (ev Q) * chartJet s m := by
    have a := (τ.chart_self hs').localMat_inv
    have b : AnalyticAt ℂ (ev Q) B.a := analyticAt_op_poly B.a Q
    unfold f
    rw [germJet_mul m (a.op_mul b) (τ.chart_self hs), germJet_mul m a b]
    rfl
  obtain ⟨C,bc,inv⟩ := τ.fixup af (T := tracks w r (⌈Y⌉₊ * pathLen k Y n)) (by
    intro z hz
    have h := τ.inverse hs hs' mat hr hz
    dsimp only at h
    rw [flatten_one] at h
    exact ⟨h.1, h.2.widen (tracks_pow hw τ.geom.anchor _)⟩)
  rw [eq] at inv
  refine ⟨⟨Q,C⟩, mat.deg, ?_, bc, ?_, ?_⟩
  · intro x p sh
    rw [← flatten_one]
    exact τ.hull mat sh hr
  · apply left_inv_eq_right_inv _ (τ.chart_dual hs)
    simpa only [Matrix.mul_assoc, Guard.jet] using inv
  · apply (left_inv_eq_right_inv (τ.chart_dual hs') _).symm
    simpa only [Matrix.mul_assoc, Guard.jet] using mul_eq_one_comm.mp inv

theorem left [CarrierClaim] [KernelClaim] (ts : Tame s v d L (m/L)) :
    ∃ G : Guard I m, G.Valid τ s (trivialStage B I) s :=
  τ.guard ts (tame_trivial τ.growth0) ts.toValid fun p hp =>
    ⟨p.symm, hp.symm, by simp [ratio, trivialStage, ts.toValid.mon_symm]⟩

theorem right [CarrierClaim] [KernelClaim] (ts : Tame s v d L (m/L)) :
    ∃ G : Guard I m, G.Valid τ (trivialStage B I) s s :=
  τ.guard (tame_trivial τ.growth0) ts ts.toValid fun p hp =>
    ⟨p, hp, by simp [ratio, trivialStage]⟩

end Ticket


/-! ## Dressing a station -/

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
  {P : Payload B S M} {g : Meters B S}

variable {i : ℕ}

/-- Full stage (includes memory). -/
def full (P : Payload B S M) (i : ℕ) := withMemory (M i) (P.stage i)

lemma full_valid (hp : P.Valid q) (hi : i ≤ q) : (full P i).Valid :=
  valid_withMemory _ (hp.stage i hi)

lemma full_along (P : Payload B S M) (i : ℕ) {x} (p : πpath B.anchor x) :
    P.along i p = ((full P (i+1)).chart p).val * P.model i * ((full P i).chart p)⁻¹.val := rfl

lemma full_letter (P : Payload B S M) (i : ℕ) (p q : B.Loop) :
    P.letter i p q = ((full P (i+1)).mon p).val * P.model i * ((full P i).mon q)⁻¹.val := rfl

structure Dress (S M : ℕ → Type) (i m : ℕ) where
  left : Guard (S (i+1) × M (i+1)) m
  right : Guard (S i × M i) m

namespace Dress

structure Valid (dr : Dress S M i m) (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
    (P : Payload B S M) : Prop where
  left : dr.left.Valid τ (full P (i+1)) (trivialStage ..) (full P (i+1))
  right : dr.right.Valid τ (trivialStage ..) (full P i) (full P i)

variable (dr : Dress S M i m) (P : Payload B S M)

/-- Dressed station. -/
def station :=
  asSeries dr.left.Q * P.station i * asSeries dr.right.Q

/-- Dressed station as function in cusp. -/
def cusp (z : ℂ) := ev dr.left.Q z * P.stationFn i z * ev dr.right.Q z


/-- Dressed station on path. -/
def along {x} (p : πpath B.anchor x) :=
  ev dr.left.Q x * P.along i p * ev dr.right.Q x

/-- Corrected action. -/
def action (t : Tape ℂ) :=
  dr.left.fixup * t.sandwichAt m i B.a (dr.station P) * dr.right.fixup

variable {P}

lemma cusp_analytic (hp : P.Valid q) (hi : i < q) :
    AnalyticOnNhd ℂ (dr.cusp P) (ball 0 B.cuspR) :=
  fun z hz => ((analyticAt_op_poly z _).op_mul (hp.analytic_stationFn hi z hz)).op_mul
    (analyticAt_op_poly z _)

lemma cusp_series (hp : P.Valid q) (hi : i < q) :
    matSeries 0 (dr.cusp P) = dr.station P := by
  have a := analyticAt_op_poly 0 dr.left.Q
  have b := hp.analytic_stationFn hi 0 (mem_ball_self B.cuspR_pos)
  unfold cusp ev
  rw [matSeries_mul (a.op_mul b) (analyticAt_op_poly ..), matSeries_mul a b,
    hp.stationFn_series hi, matSeries_poly_zero, matSeries_poly_zero]
  rfl

lemma cusp_eq (hp : P.Valid q) (hi : i < q) {x} {p : πpath B.anchor x}
    (hc : Base.LocalPath p) : dr.cusp P x = dr.along P p := by
  rw [cusp, hp.stationFn_eq hi hc, along]

end Dress

theorem Ticket.dress [CarrierClaim] [KernelClaim] (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
    (hp : P.Mild q m d R L g) (hi : i < q) :
    ∃ dr : Dress S M i m, dr.Valid τ P := by
  obtain ⟨l,hl⟩ := τ.left (tame_withMemory (M _) (tame hp hi))
  obtain ⟨r,hr⟩ := τ.right (tame_withMemory (M _) (tame hp hi.le))
  exact ⟨⟨l,r⟩,hl,hr⟩

/-! ## Comparison by rank -/

/-- Action in flat coordinates (one station call). -/
def flatStep (P : Payload B S M) (t : Tape ℂ) (m i : ℕ) :=
  dualJet (full P (i+1)) m * t.sandwichAt m i B.a (P.station i) * chartJet (full P i) m

lemma layout_flatStep (P : Payload B S M) (t : Tape ℂ) (m i : ℕ) :
    layout (flatStep P t m i) =
      warped (intoJet m (P.flat (i+1))) (layout (t.sandwich m i (P.station i)))
        (fromJet m (P.flat i)) := by
  simp only [flatStep, Tape.sandwichAt, layout_mul, layout_tensor_one]
  have a : layout (dualJet (full P (i+1)) m) =
      germJet m B.a (localMat (P.flat (i+1))) ⊗ₖ 1 :=
    layout_germJet_kron_one ..
  have b : layout (chartJet (full P i) m) =
      germJet m B.a (localMat (P.flat i)⁻¹) ⊗ₖ 1 :=
    layout_germJet_kron_one ..
  rw [a, b, warped, intoJet, fromJet, kronMulOne, kronMulOne]
  simp only [Matrix.mul_assoc]
  rfl


lemma Ticket.flatGate (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
    (hp : P.Valid q) (s : Tape ℂ) :
    P.flatGate s m q = layout
      (msteps (V := fun i => Fin m × S i × M i) (flatStep P s m) q) := by
  unfold Payload.flatGate
  generalize hr : q = j
  replace hr : j ≤ q := hr.ge
  induction j with
  | zero =>
    rw [Tape.view_zero _ _ _ _ (τ.analytic_flat hp hr), msteps, layout_one]
  | succ j ih =>
    have h := Nat.le_of_succ_le hr
    rw [Tape.view_succ _ _ _ _ _ (τ.analytic_flat hp h), ih h,
      msteps, layout_mul, layout_flatStep]

omit [Fintype I] [DecidableEq I] in
lemma Guard.jet_eq (G : Guard I m) (B : Base) :
    G.jet B = conv m m (asSeries (move (B.a:ℂ) G.Q)) := by
  rw [← matSeries_poly]; rfl

namespace Dress.Valid

variable {τ : Ticket B R r k b H q u t K ρ X N d L n m Y h} {dr : Dress S M i m}
  (hd : dr.Valid τ P)
include hd

lemma to_dual : dr.left.fixup * dr.left.jet B = dualJet (full P (i+1)) m := by
  simpa only [dualJet_trivial, Matrix.mul_one] using hd.left.to_dual

lemma to_chart : dr.right.jet B * dr.right.fixup = chartJet (full P i) m := by
  simpa only [chartJet_trivial, Matrix.mul_one] using hd.right.to_chart


theorem compare {D : ℝ} (cap : Cap S M q D) (hi : i < q) (σ : qbar →+* ℂ) :
    LowRank (spill t r h D)
      (flatStep P (t.map σ) m i - dr.action P (t.map σ)) := by
  rw [flatStep, ← hd.to_dual, ← hd.to_chart, action,
    ← Matrix.mul_assoc _ (dr.right.jet _), Matrix.mul_assoc dr.left.fixup,
    Matrix.mul_assoc dr.left.fixup, Guard.jet_eq, Guard.jet_eq]
  apply LowRank.sub_right
  apply LowRank.sub_left
  refine (((Tape.lowRank_sandwichAt_left _ _ _ _ _ hd.left.degree _).sub_right _).sub_trans
    (Tape.lowRank_sandwichAt_right _ _ _ _ _ _ hd.right.degree)).mono ?_
  rw [spill, show (3:ℝ) + 2*t.depth = (1 + (t.map σ).depth * 2) + 2 from
    by change (3:ℝ) + 2*t.depth = (1 + t.depth * 2) + 2; ring,
    mul_assoc, add_mul _ 2]
  gcongr
  · exact cap _ hi
  · exact cap _ hi.le

end Dress.Valid


/-! ## The letters -/

def letters (P : Payload B S M) (i : ℕ) (r : ℝ) (l n : ℕ) :=
  {Z | ∃ A ∈ tracks (full P (i+1)) r l, ∃ C ∈ tracks (full P i) r n,
    Z = A * P.model i * C}

lemma letters_as (hp : P.Valid q) (hi : i < q) {l Z} (hz : Z ∈ letters P i r l n) :
    ∃ p p', Short r l p ∧ Short r n p' ∧ Z = P.letter i p p' := by
  obtain ⟨_, ⟨p,hp',rfl⟩, _, ⟨u,hu,rfl⟩, rfl⟩ := hz
  exact ⟨p, u.symm, hp', hu.symm,
    by rw [full_letter, (full_valid hp hi.le).mon_symm, inv_inv]⟩

lemma letters_mono {l l' n'} (ll : l ≤ l') (nn : n ≤ n') :
    letters P i r l n ⊆ letters P i r l' n' := by
  rintro _ ⟨a,ha,c,hc,rfl⟩
  exact ⟨_, tracks_mono ll ha, _, tracks_mono nn hc, rfl⟩

lemma letters_left (hp : P.Valid q) (hi : i < q) {l a} :
    ∀ x ∈ tracks (full P (i+1)) r a, ∀ y ∈ letters P i r l n,
      x * y ∈ letters P i r (l+a) n := by
  rintro x hx _ ⟨u,hu,v,hv,rfl⟩
  rw [add_comm l a]
  exact ⟨_, tracks_mul (full_valid hp hi) hx hu, _, hv, by simp only [Matrix.mul_assoc]⟩


lemma letters_right (hp : P.Valid q) (hi : i < q) {l a} :
    ∀ x ∈ letters P i r l n, ∀ y ∈ tracks (full P i) r a,
      x * y ∈ letters P i r l (n+a) := by
  rintro _ ⟨u,hu,v,hv,rfl⟩ y hy
  exact ⟨_, hu, _, tracks_mul (full_valid hp hi.le) hv hy, Matrix.mul_assoc ..⟩

lemma letters_model (hp : P.Valid q) (hi : i < q) (ha : InCore r B.anchor) :
    P.model i ∈ letters P i r 0 0 :=
  ⟨_, ⟨_, Short.refl ha, rfl⟩, _, ⟨_, Short.refl ha, rfl⟩, by
    rw [(full_valid hp hi).mon_refl, (full_valid hp hi.le).mon_refl,
      Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]⟩

private lemma hull_mul {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {U V W} {a b p : ℝ} {A : Matrix I J ℂ} {B : Matrix J K ℂ}
    (ha : HullApprox U a p A) (hb : HullApprox V b p B)
    (h : ∀ x ∈ U, ∀ y ∈ V, x * y ∈ W) :
    HullApprox W (a+b+1) p (A * B) :=
  ha.map₂ hb (mulLinearMap ℂ) linfty_opNorm_mul h


namespace Dress.Valid

variable {τ : Ticket B R r k b H q u t K ρ X N d L n m Y h} {dr : Dress S M i m}
  (hd : dr.Valid τ P)
  (hp : P.Mild q m d R L g) (hi : i < q)
include hd hp hi

theorem hull_along {x} {p : πpath B.anchor x} (sh : Short r n p) :
    HullApprox (letters P i r (pathLen k Y n) (pathLen k Y n))
      (5*m) (4*X*m) (dr.along P p) := by
  have l := hd.left.hull sh
  have r := hd.right.hull sh
  simp only [trivialStage, inv_one, Units.val_one, Matrix.one_mul] at l
  simp only [trivialStage, Units.val_one, Matrix.mul_one] at r
  have h := hull_mul (hull_mul l
    (HullApprox.of_mem (letters_model hp.toValid hi τ.geom.anchor)
      (Nat.cast_nonneg _) (τ.model hp hi).op)
    (letters_left hp.toValid hi)) r (letters_right hp.toValid hi)
  rw [zero_add] at h
  unfold along
  rw [full_along, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (_ * _ * _)]
  exact h.weaken (by linarith only [τ.m1])


theorem hull_action (σ : qbar →+* ℂ) :
    BlockHull (letters P i r ⌈X^20⌉₊ ⌈X^20⌉₊)
      (100*purse b m) (4*X*m) (dr.action P (t.map σ)) := by
  have shell (z) (hz : z ∈ sphere 0 B.a) :
      HullApprox (letters P i r (pathLen k Y n) (pathLen k Y n))
        (5*m) (4*X*m) (dr.cusp P z) := by
    obtain ⟨x,p,rfl,sh,c⟩ := τ.outer hz
    rw [dr.cusp_eq hp.toValid hi c]
    exact hd.hull_along hp hi sh
  have con := blockHull_conv τ.kpos.le τ.outer_rad
    ((dr.cusp_analytic hp.toValid hi).mono (Ticket.outer_sub _)) shell (t.len m t.depth) m
  rw [dr.cusp_series hp.toValid hi] at con
  have sa := ((con.left (τ.shifts hi σ).op).left (Ticket.shift B m).op).right
    (Ticket.shift_neg B m).small
  refine (((hd.left.blocks.mul sa (letters_left hp.toValid hi)).mul hd.right.blocks
    (letters_right hp.toValid hi)).widen (letters_mono τ.room.length τ.room.length)).weaken ?_
  rw [Fintype.card_fin]
  linarith only [τ.len_k, τ.pk, τ.pm, τ.log_m, τ.m1]

end Dress.Valid


/-! ## Terminal guarantee -/

def words (P : Payload B S M) (i : ℕ) (r : ℝ) (n : ℕ) :=
  {Z | ∃ f g, (∀ j < i, Short r n (f j) ∧ Short r n (g j)) ∧ Z = P.word i f g}

lemma words_zero : 1 ∈ words P 0 r n :=
  ⟨fun _ => .refl _, fun _ => .refl _, by simp, by rw [Payload.word, msteps]⟩

lemma word_congr {f f' g g' : ℕ → B.Loop} (h : ∀ j < i, f j = f' j ∧ g j = g' j) :
    P.word i f g = P.word i f' g' :=
  msteps_congr fun j hj => by rw [(h j hj).1, (h j hj).2]

lemma word_succ (P : Payload B S M) (i : ℕ) (f g : ℕ → B.Loop) :
    P.word (i+1) f g = P.letter i (f i) (g i) * P.word i f g := by
  rw [Payload.word, msteps]; rfl

lemma words_succ (hp : P.Valid q) (hi : i < q) :
    ∀ x ∈ letters P i r n n, ∀ y ∈ words P i r n, x * y ∈ words P (i+1) r n := by
  rintro x hx _ ⟨f,g,h,rfl⟩
  obtain ⟨p,w,hp,hw,rfl⟩ := letters_as hp hi hx
  refine ⟨Function.update f i p, Function.update g i w, ?_, ?_⟩
  · intro j hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj|rfl
    · rw [Function.update_of_ne hj.ne, Function.update_of_ne hj.ne]
      exact h j hj
    · rw [Function.update_self, Function.update_self]
      exact ⟨hp, hw⟩
  · rw [word_succ, Function.update_self, Function.update_self]
    congr 1
    exact word_congr fun j hj =>
      ⟨(Function.update_of_ne hj.ne ..).symm, (Function.update_of_ne hj.ne ..).symm⟩

namespace Ticket

variable [CarrierClaim] [KernelClaim]
variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
variable {D : ℝ} (cap : Cap S M q D)
  (hp : P.Mild q m d R L g) (σ : qbar →+* ℂ)
include τ cap hp

theorem terminal_blocks (i : ℕ) (hi : i ≤ q) :
    ∃ F,
      LowRank (i * spill t r h D)
        (msteps (V := fun j => Fin m × S j × M j) (flatStep P (t.map σ) m) i - F) ∧
      BlockHull (words P i r ⌈X^20⌉₊) (200 * purse b m * i) (4 * X * m) F := by
  induction i with
  | zero =>
    rw [msteps, Nat.cast_zero, zero_mul, mul_zero]
    exact ⟨1, by rw [sub_self]; exact LowRank.zero, BlockHull.one words_zero⟩
  | succ i ih =>
    obtain ⟨F,lo,hF⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨dr,hd⟩ := τ.dress hp hi
    rw [Nat.cast_succ, msteps, add_mul, one_mul]
    refine ⟨_, (lo.sub_left _).sub_trans ((hd.compare cap hi σ).sub_right F),
      ((hd.hull_action hp hi σ).mul hF (words_succ hp.toValid hi)).weaken ?_⟩
    rw [Fintype.card_fin]
    linarith only [τ.pm, τ.m1, τ.log_m]


theorem terminal {A : Alphabet B} (ha : AlphabetReady A q r X N) :
    ∃ f, (∀ a, MatSmall (H*m) (f a)) ∧ MatSmall (H*m) (P.expansion m q A f) ∧
      Near (ρ * m * D) (-(K*m)) (P.flatGate (t.map σ) m q) (P.expansion m q A f) := by
  obtain ⟨F,lo,hF⟩ := τ.terminal_blocks cap hp σ q le_rfl
  obtain ⟨f,hf,hv,err⟩ := hF.extract (fun a => P.word q (A.out a) (A.inp a)) (by
    rintro _ ⟨f,g,h,rfl⟩
    obtain ⟨a,h⟩ := ha.support f g h
    exact ⟨a, word_congr h⟩)
  have allow : 200 * purse b m * q + m ≤ H*m := by
    linarith only [τ.total, τ.pm, τ.p0, mul_nonneg τ.p0 (Nat.cast_nonneg q)]
  have allow' : 200 * purse b m * q + Real.log m ≤ H*m :=
    (add_le_add le_rfl τ.log_m).trans allow
  rw [Fintype.card_fin] at hv err
  refine ⟨f, fun a => (hf a).mono (by linarith only [allow, τ.m1]),
    (Paid.of_op hv).layout.small.mono allow', ?_⟩
  rw [τ.flatGate hp.toValid, Payload.expansion]
  exact Pert.layout (r := ρ*m*D) ⟨F, lo.mono (τ.rank cap.nonneg), (Paid.of_op err).mono
    (by linarith only [allow', τ.HX_m, τ.Km, τ.Xm, τ.m1])⟩ |>.near

end Ticket
end OAI.NumberTheory.Transcendence.MumfordTate.L.Jet
