module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.JetTicket
public import OAI.NumberTheory.Transcendence.MumfordTate.L.CuspDisk
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Pert

/-!
# Costs and bridging in the analytic jet programs

* Estimates for coordinate changes between physical and flat (no
localization needed).
* Estimates on cusp circles via the short path test.
* Basic costs for ordinary payloads (the raw and physical
coordinates coincide).
* The ideal action.
* Bridging two ordinary payloads.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
theorem conv_sub {R I J : Type} [Ring R] (m n : ℕ) (F G : Matrix I J (PowerSeries R)) :
    conv m n (F-G) = conv m n F - conv m n G := by
  ext i j
  by_cases h : j.1.val ≤ i.1.val <;> simp [conv, h]

lemma Cap.nonneg {S M : ℕ → Type}
    [∀ i, Fintype (S i)] [∀ i, Fintype (M i)] {q : ℕ} {D : ℝ}
    (h : Cap S M q D) : 0 ≤ D :=
  le_trans (Nat.cast_nonneg _) (h q le_rfl)
end OAI.NumberTheory.Transcendence.MumfordTate.L

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Jet

open Curves Curves.Kernel Metric
open Real (exp)

open Matrix MatrixApprox
open Path.Homotopic.Quotient
open scoped Matrix.Norms.Operator Kronecker

variable {B : Base} {R r k b H : ℝ}
variable {q : ℕ} {u : ℕ → B.Loop} {t : Tape qbar}
variable {K ρ X N L Y : ℝ} {n d m h : ℕ}
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
  {P : Payload B S M} {g : Meters B S}

namespace Ticket
variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
include τ


variable {i : ℕ} {I : Type} [Fintype I] [DecidableEq I]

lemma analytic_near {v : B.plane → GL I ℂ} (hv : Around v R) :
    AnalyticOnNhd ℂ (localMat v) (closedBall B.a (exp (-k))) :=
  fun z hz => analyticAt_op_iff.mpr (fun i j => hv i j z
    ((mem_closedBall.mp hz).trans_lt τ.radR))

lemma analytic_self {v : B.plane → GL I ℂ} (hv : Around v R) :
    AnalyticAt ℂ (localMat v) B.a :=
  analyticAt_op_iff.mpr (hv.at_anchor τ.pos)

/-- One endpoint jet of a function bounded on the anchor disk. -/
lemma endpoint {f : ℂ → Matrix I I ℂ}
    (ha : AnalyticOnNhd ℂ f (closedBall B.a (exp (-k))))
    (hb : ∀ z ∈ closedBall (B.a:ℂ) (exp (-k)), ‖f z‖ ≤ exp (5*m)) :
    Paid (2*(k*m)) (germJet m B.a f) := by
  refine (paid_conv_matSeries m m τ.kpos.le le_rfl ha
    (fun z hz => hb z (sphere_subset_closedBall hz))).mono ?_
  linarith only [τ.km, τ.m1]

omit τ in
lemma anchor_shift (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Paid (2*m) (shiftMatrix m m z) := by
  refine (Paid.shiftMatrix m m (a := 0) le_rfl (Real.exp_zero.symm ▸ hz)).mono ?_
  rw [add_zero, mul_comm]
  gcongr
  linarith only [fee_le (K := ℂ)]


omit τ in
lemma shift (B : Base) (m : ℕ) : Paid (2*m) (shiftMatrix m m (B.a:ℂ)) :=
  anchor_shift m (B.norm_a.le.trans (small_a B))

omit τ in
lemma shift_neg (B : Base) (m : ℕ) : Paid (2*m) (shiftMatrix m m (-(B.a:ℂ))) :=
  anchor_shift m (by rw [norm_neg, B.norm_a]; exact small_a B)

omit [DecidableEq I] in
lemma paid_small {J : Type} [Fintype J] {A : Matrix I J ℂ}
    (hp : Paid (2*(k*m)) A) : MatSmall (H*m) A :=
  hp.small.mono (by linarith only [τ.km, τ.m1, τ.pk, τ.wh])

omit τ in
lemma around_g (hp : P.Mild q m d R L g) (hi : i ≤ q) :
    Around (g i) R := by
  rcases hp.regular with rfl|h
  · exact Around.one
  · exact (h i hi).2

lemma around_flat (hp : P.Valid q) (hi : i ≤ q) :
    Around (P.flat i) R :=
  (hp.stage i hi).around_inv τ.toJetGeometry

lemma analytic_flat (hp : P.Valid q) (hi : i ≤ q) :
    AnalyticAt ℂ (localMat (P.flat i)) B.a :=
  τ.analytic_self (τ.around_flat hp hi)

lemma paid_rel (hp : P.Mild q m d R L g) (hi : i ≤ q) :
    Paid (2*(k*m)) (germJet m B.a (localMat (g i * (P.flat i)⁻¹))) ∧
    Paid (2*(k*m)) (germJet m B.a (localMat (P.flat i * (g i)⁻¹))) := by
  have ag := around_g hp hi
  have af := τ.around_flat hp.toValid hi

  have bound (z) (hz : z ∈ closedBall (B.a:ℂ) (exp (-k))) :
      BothLE (exp (5*m)) ((g i * (P.flat i)⁻¹) (toU _ z)) :=
    ((tame hp hi).paid
      (τ.pathQ ((τ.anchor_reach hz).2.1.mono_length τ.n1))).mono (Real.exp_le_exp.mpr
      (by linarith only [τ.growth, τ.m1]))
  refine ⟨τ.endpoint (τ.analytic_near (ag.mul af.inv)) (fun z hz => (bound z hz).1),
    τ.endpoint (τ.analytic_near (af.mul ag.inv)) ?_⟩
  rw [show P.flat i * (g i)⁻¹ = (g i * (P.flat i)⁻¹)⁻¹ by rw [_root_.mul_inv_rev, inv_inv]]
  exact fun z hz => (bound z hz).2

lemma physical (hp : P.Mild q m d R L g) (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.view m q g P.station) ∧
    StateFrom (H*m) (t'.view m q g P.station) (P.flatGate t' m q) := by
  have ag {i} hi := τ.analytic_self (around_g hp (i := i) hi)
  have af {i} hi := τ.analytic_flat hp.toValid (i := i) hi
  obtain ⟨g0,f0⟩ := τ.paid_rel hp (Nat.zero_le q)
  obtain ⟨gq,fq⟩ := τ.paid_rel hp le_rfl
  exact ⟨⟨_,_,τ.paid_small fq,τ.paid_small g0,t'.view_eq_warped _ _ _ _ _
    (af (Nat.zero_le _)) (af le_rfl) (ag (Nat.zero_le _)) (ag le_rfl)⟩,
    ⟨_,_,τ.paid_small gq,τ.paid_small f0,t'.view_eq_warped _ _ _ _ _
    (ag (Nat.zero_le _)) (ag le_rfl) (af (Nat.zero_le _)) (af le_rfl)⟩⟩


lemma ordinary_coord (hp : P.Mild q m d R L 1) (hi : i ≤ q) :
    MatSmall (H*m) (intoJet m (P.flat i)) ∧ MatSmall (H*m) (fromJet m (P.flat i)) := by
  obtain ⟨u,v⟩ := τ.paid_rel hp hi
  rw [Pi.one_apply, one_mul] at u
  rw [Pi.one_apply, inv_one, mul_one] at v
  exact ⟨(v.mul ((shift B m).kron_one _)).small.mono
      (by linarith only [τ.km, τ.pk, τ.m1, τ.wh]),
    (((shift_neg B m).kron_one _).mul u).small.mono
      (by linarith only [τ.km, τ.pk, τ.m1, τ.wh])⟩

lemma ordinary (hp : P.Mild q m d R L 1) (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.gate m q P.station) ∧
    StateFrom (H*m) (t'.gate m q P.station) (P.flatGate t' m q) := by
  obtain ⟨u0,v0⟩ := τ.ordinary_coord hp (Nat.zero_le q)
  obtain ⟨uq,vq⟩ := τ.ordinary_coord hp le_rfl
  exact ⟨⟨_,_,uq,v0,rfl⟩,⟨_,_,vq,u0,t'.gate_eq_warped_view _ _ _ _
    (τ.analytic_flat hp.toValid (Nat.zero_le _)) (τ.analytic_flat hp.toValid le_rfl)⟩⟩


/-! ## Reaching the circles -/

lemma circle {z : ℂ} (hz : (B.a:ℝ)/4 ≤ ‖z‖) (hu : ‖z‖ < B.cuspR) :
    ∃ (x : B.plane) (p : πpath B.anchor x),
      (x:ℂ) = z ∧ Short r n p ∧ Base.LocalPath p := by
  let x : B.plane := ⟨z, B.plane_of_cusp (by linarith only [B.pos_real, hz]) hu.le⟩
  obtain ⟨p,hc,hp⟩ := Base.exists_short_inCusp (x := x) τ.geom hu hz
  exact ⟨_,_,rfl,hp.mono_length τ.n100,hc.localPath⟩

lemma outer {z : ℂ} (hz : z ∈ sphere 0 B.a) :
    ∃ (x : B.plane) (p : πpath B.anchor x),
      (x:ℂ) = z ∧ Short r n p ∧ Base.LocalPath p := by
  rw [mem_sphere_zero_iff_norm] at hz
  exact τ.circle (by rw [hz]; linarith only [B.pos_real]) (hz.trans_lt B.anchor_lt)

omit τ in
lemma outer_sub (B : Base) : closedBall (0:ℂ) B.a ⊆ ball 0 B.cuspR :=
  closedBall_subset_ball B.anchor_lt

lemma outer_rad : exp (-k) ≤ (B.a:ℝ) := τ.rad_a.trans (by linarith only [B.pos_real])

/-! ## Ordinary tape costs -/

lemma model (hp : P.Mild q m d R L g) (hi : i < q) :
    Paid m (P.model i) :=
  (Paid.of_op (hp.size i hi)).mono τ.growth


variable {x : B.plane} {p : πpath B.anchor x}

lemma ordinary_chart (hp : P.Mild q m d R L 1) (hi : i ≤ q)
    (sh : Short r n p) :
    BothLE (exp m) ((P.stage i).chart p) := by
  have ha := (tame hp hi).paid (τ.pathQ sh)
  rw [Pi.one_apply, Pi.one_apply, one_mul] at ha
  exact ha.mono (Real.exp_le_exp.mpr τ.growth)

lemma ordinary_along (hp : P.Mild q m d R L 1) (hi : i < q)
    (sh : Short r n p) :
    Paid (3*m) (P.along i p) :=
  (Paid.warped (.of_op (τ.ordinary_chart hp hi sh).1)
    (τ.model hp hi) (.of_op (τ.ordinary_chart hp hi.le sh).2)).mono (by linarith only)

lemma ordinary_station (hp : P.Mild q m d R L 1) (hi : i < q)
    {z} (hz : z ∈ sphere 0 B.a) :
    Paid (3*m) (P.stationFn i z) := by
  obtain ⟨x,p,rfl,sh,c⟩ := τ.outer hz
  rw [hp.stationFn_eq hi c]
  exact τ.ordinary_along hp hi sh


lemma ordinary_sandwich (hp : P.Mild q m d R L 1) (hi : i < q) (σ : qbar →+* ℂ) :
    Paid (10 * purse b m) ((t.map σ).sandwich m i (P.station i)) := by
  rw [Tape.sandwich, ← hp.stationFn_series hi]
  refine (((τ.shifts hi σ).kron_one _).mul
    (paid_conv_matSeries (t.len m t.depth) m τ.kpos.le τ.outer_rad
      ((hp.analytic_stationFn hi).mono (outer_sub B))
      (fun _ hz => (τ.ordinary_station hp hi hz).op))).mono ?_
  linarith only [τ.len_k, τ.pm, τ.m1]

lemma ordinary_small (hp : P.Mild q m d R L 1) (σ : qbar →+* ℂ) :
    MatSmall (H*m) ((t.map σ).gate m q P.station) := by
  have bound := (Paid.steps (X := fun i => Fin m × S i × M i)
    (fun i hi => τ.ordinary_sandwich hp hi σ)).layout
  refine bound.small.mono ?_
  refine le_trans ?_ τ.total
  have := τ.p0
  gcongr
  · norm_num
  · simp


/-! ## Ideal -/

lemma ideal_step (hp : P.Mild q m d R L g) (hi : i < q) :
    Paid (5*(m/L)) (P.letter i (u i) (u i)) :=
  (Paid.warped (.of_op ((tame hp hi).loop (τ.quick_goal hi)).1)
    (.of_op (hp.size i hi)) (.of_op ((tame hp hi.le).loop (τ.quick_goal hi)).2)).mono
    (by linarith only)

lemma ideal (hp : P.Mild q m d R L g) :
    MatSmall m (P.ideal m q u) := by
  have pw : Paid (5*(m/L)*q) (P.word q u u) :=
    Paid.steps (X := fun i => S i × M i) (fun i hi => τ.ideal_step hp hi)
  refine (Paid.one.kron pw).layout.small.mono ?_
  rw [zero_add, mul_right_comm]
  have l : 5*q ≤ L :=
    (show 5*q ≤ k by linarith only [τ.qR, τ.k100, τ.large]).trans
      (τ.bk.trans (τ.bX.trans τ.XL))
  exact (mul_le_mul_of_nonneg_right l τ.growth0).trans (mul_div_cancel₀ _ τ.Lpos.ne').le

end Ticket


/-! ## Costs of gauges in ordinary bridges -/

open scoped Polynomial

/-- Undo the normalized flat coordinates. -/
def raw {I : Type} [Fintype I] [DecidableEq I]
    (s s' : Stage B I) (W : GL I ℂ) {x} (p : πpath B.anchor x) :=
  twist (s'.chart p * W) (s.chart p)

lemma raw_flatten {I : Type} [Fintype I] [DecidableEq I]
    (s s' : Stage B I) (W : GL I ℂ) {x} (p : πpath B.anchor x) (A) :
    raw s s' W p (flatten s s' W p A) = A := by
  rw [raw, flatten, twist_twist, ← _root_.mul_inv_rev, mul_inv_cancel, mul_inv_cancel, twist_one]

namespace Ticket

variable {Λ : Packet B.poles r Y h} {P' : Payload B S M} {i : ℕ}
  {W : GL (S i) ℂ} {Q : Matrix (S i) (S i) ℂ[X]}

variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
variable (hp : P.Mild q m d R L 1) (hp' : P'.Mild q m d R L 1) (hi : i ≤ q)
  (hw : BothLE (exp (m/L)) W)
  (mat : Matched Λ n (P.stage i) (P'.stage i) W Q)

include τ hp hp' hi hw


lemma raw_norm {x} {p : πpath B.anchor x} (sh : Short r n p) (A) :
    ‖raw (P.stage i) (P'.stage i) W p A‖ ≤ exp (3*m) * ‖A‖ := by
  have tw := twist_norm ((τ.ordinary_chart hp' hi sh).mul
    (hw.mono (Real.exp_le_exp.mpr τ.growth))) (τ.ordinary_chart hp hi sh) A
  rw [← Real.exp_add, ← Real.exp_add, show (m:ℝ)+m+m = 3*m by ring] at tw
  exact tw

include mat

lemma raw_ev {x} {p : πpath B.anchor x} (sh : Short r n p) :
    Paid (4*m) (ev Q x) := by
  rw [← raw_flatten (P.stage i) (P'.stage i) W p (ev Q x)]
  refine Paid.of_op ((τ.raw_norm hp hp' hi hw sh _).trans
    ((mul_le_mul_of_nonneg_left (τ.flat_paid mat sh).op (Real.exp_nonneg _)).trans ?_))
  rw [← Real.exp_add, show (3:ℝ)*m + m = 4*m by ring]

lemma raw_conv : Paid (10*purse b m) (conv m m (asSeries Q)) := by
  rw [← matSeries_poly_zero Q]
  refine (paid_conv_matSeries _ _ τ.kpos.le τ.outer_rad
    (fun z _ => analyticAt_op_poly z Q) (b := 4*m) ?_).mono ?_
  · intro z hz
    obtain ⟨x,p,rfl,sh,-⟩ := τ.outer hz
    exact (τ.raw_ev hp hp' hi hw mat sh).op
  · linarith only [τ.pm, τ.pk, τ.m1]


lemma raw_inv {z : ℂ} (hz : z ∈ closedBall (B.a:ℂ) (exp (-k))) :
    IsUnit (ev Q z) ∧ ‖(ev Q z)⁻¹‖ ≤ exp (5*m) := by
  let p := direct B.anchor (toU _ z)
  let F := flatten (P.stage i) (P'.stage i) W p (ev Q z)
  obtain ⟨hu, hinv⟩ := τ.inverse (S := Set.univ)
    (hp.stage i hi) (hp'.stage i hi) mat (by simp) hz
  have paid : Paid m F⁻¹ := Paid.of_op hinv.norm_le
  have sh := (τ.anchor_reach hz).2.1.mono_length τ.n1
  rw [← raw_flatten (P.stage i) (P'.stage i) W p (ev Q z), raw, twist_apply]
  refine ⟨(Units.isUnit _ |>.mul hu).mul (Units.isUnit _), ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← GeneralLinearGroup.coe_inv,
    inv_inv, ← GeneralLinearGroup.coe_inv]
  have hc := (τ.ordinary_chart hp' hi sh).mul hw
  rw [← Real.exp_add] at hc
  exact ((Paid.of_op (τ.ordinary_chart hp hi sh).1).mul
    (paid.mul (Paid.of_op hc.2))).op.trans (Real.exp_le_exp.mpr
      (by linarith only [τ.growth, τ.m1]))


lemma raw_return :
    ∃ C, Paid (10*purse b m) C ∧
      LowRank (deg r h * Fintype.card (S i)) (C * conv m m (asSeries Q) - 1) := by
  let f := fun z => (ev Q z)⁻¹
  have ha : AnalyticOnNhd ℂ f (closedBall B.a (exp (-k))) :=
    fun z hz => (analyticAt_op_poly z Q).op_inv (τ.raw_inv hp hp' hi hw mat hz).1
  have pc := τ.endpoint ha (fun _ hz => (τ.raw_inv hp hp' hi hw mat hz).2)
  have id : germJet m B.a f * conv m m (asSeries (move (B.a:ℂ) Q)) = 1 := by
    rw [← matSeries_poly, ← germJet_mul m (ha _ (mem_closedBall_self (Real.exp_nonneg _)))
      (analyticAt_op_poly B.a Q), ← germJet_one m B.a]
    refine germJet_congr m ?_
    filter_upwards [closedBall_mem_nhds (B.a:ℂ) (Real.exp_pos (-k))] with z hz
    exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (τ.raw_inv hp hp' hi hw mat hz).1)
  refine ⟨_, ?_, lowRank_conv_poly_inv Q mat.deg B.a _ id⟩
  exact ((((shift_neg B m).kron_one _).mul pc).mul ((shift B m).kron_one _)).mono
    (by linarith only [τ.pm, τ.pk, τ.m1])

end Ticket

/-! ## Defects -/

section Defect
variable {I J U V : Type}
  [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]
  (A A' : Matrix (J × V) (I × U) ℂ)

def disc (F : Matrix J J ℂ) (G : Matrix I I ℂ) :=
  (F ⊗ₖ 1) * A - A' * (G ⊗ₖ 1)



lemma sum_kron {α I J U V : Type} (s : Finset α)
    (f : α → Matrix I J ℂ) (g : Matrix U V ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ g = ∑ i ∈ s, f i ⊗ₖ g := by
  ext
  simp [Matrix.sum_apply, Finset.sum_mul]

lemma disc_sum {α : Type} (s : Finset α) (c : α → ℂ)
    (F : α → Matrix J J ℂ) (G : α → Matrix I I ℂ) :
    disc A A' (∑ i ∈ s, c i • F i) (∑ i ∈ s, c i • G i) =
    ∑ i ∈ s, c i • disc A A' (F i) (G i) := by
  simp only [disc, sum_kron, smul_kronecker, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, Finset.sum_sub_distrib]

lemma disc_sub (F F' : Matrix J J ℂ) (G G' : Matrix I I ℂ) :
    disc A A' (F - F') (G - G') = disc A A' F G - disc A A' F' G' := by
  simp only [disc, sub_kronecker, Matrix.sub_mul, Matrix.mul_sub]
  abel

variable {A A'} {F : Matrix J J ℂ} {G : Matrix I I ℂ} {a e : ℝ}

lemma paid_disc (ha : Paid a A) (ha' : Paid a A') (hf : Paid e F) (hg : Paid e G) :
    Paid (e + a + fee ℂ) (disc A A' F G) :=
  ((hf.kron_one _).mul ha).sub ((ha'.mul (hg.kron_one _)).mono (add_comm a e).le)


lemma pert_disc (ha : Paid a A) (ha' : Paid a A')
    {α : Type} {s : Finset α} {c : α → ℂ}
    {f : α → Matrix J J ℂ} {g : α → Matrix I I ℂ}
    (hf : Paid e (F - ∑ i ∈ s, c i • f i))
    (hg : Paid e (G - ∑ i ∈ s, c i • g i))
    {d : ℝ} {E : Matrix (I × U) (I × U) ℂ} (hE : LowRank d E)
    (hs : ∀ i ∈ s, disc A A' (f i) (g i) * E = disc A A' (f i) (g i)) :
    Pert d (e+a+fee ℂ) (disc A A' F G) 0 := by
  let Z := ∑ i ∈ s, c i • disc A A' (f i) (g i)
  have ze : Z * E = Z := by
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [Matrix.smul_mul, hs i hi]
  refine Pert.iff_diff.mpr ⟨Z, ze ▸ hE.mul_left Z, ?_⟩
  unfold Z
  rw [sub_zero, ← disc_sum, ← disc_sub]
  exact paid_disc ha ha' hf hg

variable (A A' F G)

lemma disc_warp [DecidableEq I] [DecidableEq J] (u u' : GL J ℂ) (v v' : GL I ℂ) :
    disc (warped u.val A v⁻¹.val) (warped u'.val A' v'⁻¹.val) F G =
    warped u'.val (disc A A' (u'⁻¹.val * F * u.val) (v'⁻¹.val * G * v.val)) v⁻¹.val := by
  unfold disc warped
  rw [Matrix.mul_sub, Matrix.sub_mul]; congr 1
  · rw [← Matrix.mul_assoc (u'.val ⊗ₖ _), ← kronMulOne, ← Matrix.mul_assoc u'.val,
      ← Matrix.mul_assoc u'.val, Units.mul_inv, Matrix.one_mul, kronMulOne]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc (u'.val ⊗ₖ _) (A' * _), Matrix.mul_assoc A', ← kronMulOne,
      Matrix.mul_assoc _ v.val, Units.mul_inv, Matrix.mul_one, kronMulOne]
    simp only [Matrix.mul_assoc]

end Defect


/-! ## Station defect for bridges -/

namespace Ticket

variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
include τ

variable {Λ : Packet B.poles r Y h} {P' : Payload B S M}
  {W : ∀ i, GL (S i) ℂ} {Q : ∀ i, Matrix (S i) (S i) ℂ[X]}
  {i : ℕ} {D : ℝ} {E : Matrix (S i × M i) (S i × M i) ℂ}
  {x : B.plane} {p : πpath B.anchor x}

variable (hp : P.Mild q m d R L 1) (hp' : P'.Mild q m d R L 1)
  (hw : ∀ i ≤ q, BothLE (exp (m/L)) (W i))
  (mat : ∀ i ≤ q, Matched Λ n (P.stage i) (P'.stage i) (W i) (Q i))
include hw mat

omit τ [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private lemma via_error (hi : i ≤ q) (sh : Short r n p) :
    Paid (m/L + -Y*h/2)
      (((P'.stage i).chart p)⁻¹.val * ev (Q i) x * ((P.stage i).chart p).val -
        ∑ j ∈ (Λ.w B.anchor x).support, Λ.w B.anchor x j •
          (P.via P' W i (j.trans p.symm)).val) := by
  have ha := (Paid.of_op (hw i hi).1).mul
    (Paid.of_op ((mat i hi).match_ sh).error)
  rw [Matrix.mul_sub, flatten, twist_apply, inv_inv, Matrix.mul_sum] at ha
  simpa only [Matrix.mul_smul, ratio, Payload.via, Units.val_mul,
    ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] using ha

include hp hp'
variable (hi : i < q) (hE : LowRank (D/N) E)
  (hs : ∀ w, Quick N w → P.defect P' W i w * E = P.defect P' W i w)
include hi hE hs

theorem pert_disc_along (sh : Short r n p) :
    Pert (D/N) (-3*(X*m))
      (disc (P.along i p) (P'.along i p) (ev (Q (i+1)) x) (ev (Q i) x)) 0 := by
  rw [Payload.along, Payload.along, disc_warp, warped]
  have hu := (Paid.of_op (τ.ordinary_chart hp' hi sh).1).kron_one (M (i+1))
  have hv := (Paid.of_op (τ.ordinary_chart hp hi.le sh).2).kron_one (M i)
  have hz := ((pert_disc (τ.model hp hi) (τ.model hp' hi)
    (via_error hw mat hi sh) (via_error hw mat hi.le sh) hE
    (fun _ hj => hs _ (τ.label_quick sh hj))).left hu).right hv
  rw [Matrix.mul_zero, Matrix.zero_mul] at hz
  refine hz.mono le_rfl ?_
  linarith only [τ.growth, τ.m1, τ.Xm, τ.room.prec, fee_le (K := ℂ)]

omit hp hp' hi hw mat hE hs in
theorem pert_sample {I J : Type} [Fintype I] [Fintype J] {f : ℂ → Matrix I J ℂ}
    (ha : AnalyticOnNhd ℂ f (ball 0 B.cuspR))
    (hb : ∀ z ∈ sphere 0 B.a, Paid (10*m) (f z))
    (hc : ∀ {x : B.plane} {p : πpath B.anchor x}, Short r n p → Base.LocalPath p →
      Pert (D/N) (-3*(X*m)) (f x) 0) :
    Pert ((⌈20*(X*m)⌉₊ + m + 1)*(D/N)) (-2*(X*m))
      (conv (t.len m t.depth) m (matSeries 0 f)) 0 := by
  have eq : 2 * ((B.a:ℝ)/2) = B.a := by ring
  have hl := Nat.le_ceil (20*(X*m))
  refine (Sampling.pert_conv (b := 10*m) (e := -3*(X*m)) τ.rad_a
    (by linarith only [small_a B]) ?_ ?_ ?_ m ?_ ?_).mono le_rfl ?_
  · rw [eq]; exact ha.mono (outer_sub B)
  · rw [eq]; exact fun z hz => (hb z hz).op
  · intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨x,p,rfl,sh,localP⟩ := τ.circle (z := z) (by linarith only [hz, B.pos_real])
      (by linarith only [hz, B.pos_real, B.anchor_lt])
    exact hc sh localP
  · exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [hl, τ.len, τ.wx, τ.p0])
  · linarith only [hl, τ.Xm, τ.m1]
  · linarith only [τ.len_k, τ.wx, τ.pm, τ.m1]


theorem pert_station :
    Pert ((⌈20*(X*m)⌉₊ + m + 1)*(D/N)) (-2*(X*m))
      (conv (t.len m t.depth) m (P'.station i * (asSeries (Q i) ⊗ₖ 1)))
      (conv (t.len m t.depth) m ((asSeries (Q (i+1)) ⊗ₖ 1) * P.station i)) := by
  have a (z) (j) : AnalyticAt ℂ (fun w => ev (Q j) w ⊗ₖ (1 : Matrix (M j) (M j) ℂ)) z :=
    (analyticAt_op_poly z _).op_kron analyticAt_const
  have c := hp.analytic_stationFn hi
  have d := hp'.analytic_stationFn hi
  have l z hz := (a z (i+1)).op_mul (c z hz)
  have r z hz := (d z hz).op_mul (a z i)
  refine ((τ.pert_sample
    (f := fun z => disc (P.stationFn i z) (P'.stationFn i z) (ev (Q (i+1)) z) (ev (Q i) z))
    (fun z hz => (l z hz).sub (r z hz)) ?_ ?_).sub_congr ?_).symm
  · intro z hz
    obtain ⟨x,p,rfl,sh,-⟩ := τ.outer hz
    have g {i} hi := τ.raw_ev hp hp' (i := i) hi (hw i hi) (mat i hi) sh
    exact (paid_disc (τ.ordinary_station hp hi hz) (τ.ordinary_station hp' hi hz)
      (g hi) (g hi.le)).mono (by linarith only [τ.m1, fee_le (K := ℂ)])
  · intro x p sh hc
    rw [hp.stationFn_eq hi hc, hp'.stationFn_eq hi hc]
    exact τ.pert_disc_along hp hp' hw mat hi hE hs sh

  · have hz : (0:ℂ) ∈ ball 0 B.cuspR := mem_ball_self B.cuspR_pos
    unfold disc
    rw [sub_zero, matSeries_sub (l 0 hz) (r 0 hz), matSeries_mul (a ..) (c _ hz),
      matSeries_mul (d _ hz) (a ..), hp.stationFn_series hi, hp'.stationFn_series hi]
    simp only [matSeries_kronecker_one, ev, matSeries_poly_zero, conv_sub]

omit hi hw mat hE hs

theorem bridge [CarrierClaim] [KernelClaim] (cap : Cap S M q D)
    (link : P.Linked P' q D N (m/L)) (σ : qbar →+* ℂ) :
    ∃ C F, MatSmall (H*m) C ∧ MatSmall (H*m) F ∧
      Near (ρ * m * D) (-(K*m)) ((t.map σ).gate m q P.station)
        (warped C ((t.map σ).gate m q P'.station) F) := by
  obtain ⟨W, hw, hs⟩ := link
  obtain ⟨Λ⟩ := τ.packet
  choose! Q mat using fun i hi =>
    τ.license.obtain_match Λ (tame hp hi) (tame hp' hi) (hw i hi)
  obtain ⟨C, hc, hr⟩ := τ.raw_return hp hp' le_rfl (hw _ le_rfl) (mat _ le_rfl)
  have hi0 := Nat.zero_le q
  have hf := τ.raw_conv hp hp' hi0 (hw _ hi0) (mat _ hi0)
  have ph : 10*purse b m ≤ H*m := by linarith only [τ.p0, τ.wh]
  have p0 := τ.p0
  refine ⟨_, _, hc.small.mono ph, hf.small.mono ph, ?_⟩
  refine (((t.map σ).pert_bridge cap
    (fun i hi => (τ.shifts hi σ).mono (show purse b m ≤ 10 * _ by linarith only [p0]))
    (fun i hi => τ.ordinary_sandwich hp hi σ) (fun i hi => τ.ordinary_sandwich hp' hi σ)
    Q (fun i hi => (mat i hi).deg)
    (fun i hi => (hs i hi).elim fun _ he => τ.pert_station hp hp' hw mat hi he.1 he.2)
    (by positivity) (by positivity) hc (.low hr)).mono (τ.bridge_rank cap.nonneg) ?_).near
  have ta : 10 * purse b m + fee ℂ ≤ 1000 * purse b m := by
    linarith only [τ.pm, τ.m1, fee_le (K := ℂ)]
  linarith only [(mul_le_mul_of_nonneg_right ta (by positivity)).trans τ.total, τ.Km, τ.HX_m]

end Ticket

end OAI.NumberTheory.Transcendence.MumfordTate.L.Jet
