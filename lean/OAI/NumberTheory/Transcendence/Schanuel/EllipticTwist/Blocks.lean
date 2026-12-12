module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Fourier
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Spectrum
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LocalBound
import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Reading

/-! # Block matrix actions for the elliptic twist

Conclude classical proxy `EllipticTwist.HasComparison` from MatrixAction
rules and inputs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

namespace Reflection
open ComplexGL Metric CAT

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X Q : Type} [Fintype Q] [DecidableEq Q]

lemma prism_mul {a b : Block} (ha : a.det = 1) (hb : b.det = 1) :
    prism (a*b) = prism a * prism b := by
  apply Units.ext
  rw [prism_val (by rw [Matrix.det_mul,ha,hb,one_mul]), Units.val_mul, prism_val ha,prism_val hb]

lemma panel_mul {a b : Controls X Q} (ha : valid a) (hb : valid b) :
    panel (a*b) = panel a * panel b := by
  funext x
  rw [Pi.mul_apply,panel,panel,panel,← map_mul]
  exact congrArg ComplexGL.block (funext fun q => prism_mul (ha x q) (hb x q))

lemma block_val (g : Q → ComplexGL (Fin 2)) :
    (block g).val = Matrix.reindex (Equiv.prodComm ..) (Equiv.prodComm ..)
      (Matrix.blockDiagonal fun q => (g q).val) := rfl

lemma reel (f : ℂ → Controls X Q)
    (hf : ∀ z ∈ closedBall (0 : ℂ) 1, valid (f z))
    (hc : ∀ x q a b, ContinuousOn (fun z => f z x q a b) (closedBall 0 1))
    (hd : ∀ x q a b, DifferentiableOn ℂ (fun z => f z x q a b) (ball 0 1)) :
    HolomorphicDisk (fun z => panel (f z)) where
  continuousOn x i j := by
    simp only [panel,block_apply]
    by_cases e : i.1 = j.1
    · simp only [ite_eq_left e]
      exact (hc x i.1 i.2 j.2).congr (fun z hz => by rw [prism_val (hf z hz x i.1)])
    · simp [e]; exact continuousOn_const
  differentiableOn x i j := by
    simp only [panel,block_apply]
    by_cases e : i.1 = j.1
    · simp only [ite_eq_left e]
      exact (hd x i.1 i.2 j.2).congr
        (fun z hz => by rw [prism_val (hf z (ball_subset_closedBall hz) x i.1)])
    · simp [e]
  det z hz x := by
    rw [panel,block_val,Matrix.det_reindex_self,Matrix.det_blockDiagonal]
    exact Finset.prod_eq_one fun q _ =>
      (congrArg Matrix.det (prism_val (hf z hz x q))).trans (hf z hz x q)

open scoped Matrix.Norms.L2Operator in
def bounded (g : ComplexGL Q) (h : ℝ) : Prop :=
  ‖g.val‖ ≤ Real.exp h ∧ ‖g⁻¹.val‖ ≤ Real.exp h

open scoped Matrix.Norms.L2Operator in
lemma bounded_block (g : Q → ComplexGL (Fin 2)) {h : ℝ} (hg : ∀ q, bounded (g q) h) :
    bounded (block g) h := by
  unfold bounded
  rw [← map_inv, block_val, block_val, Matrix.l2_opNorm_reindex, Matrix.l2_opNorm_reindex,
    Matrix.l2_opNorm_blockDiagonal,Matrix.l2_opNorm_blockDiagonal]
  exact ⟨(pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr (fun q => (hg q).1),
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr (fun q => (hg q).2)⟩

open scoped Matrix.Norms.Elementwise

lemma bounded_prism {a : Block} {h : ℝ} (ha : a.det = 1) (hb : ‖a‖ ≤ Real.exp h) :
    bounded (prism a) (h+3) := by
  have four : (Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2) * Real.exp h ≤
      Real.exp (h + 3) := by
    rw [add_comm,Real.exp_add]
    gcongr
    simp
    linarith [Real.add_one_le_exp 3]
  rw [bounded,prism_val ha,prism_inv ha]
  constructor <;> refine (Matrix.l2_opNorm_le_of_entry _ ?_).trans four <;>
    exact (Matrix.norm_le_iff (Real.exp_pos _).le).mp (by first | assumption |
      exact (adjugate_bound a).trans hb)

variable [Alphabet X] [Alphabet Q]

lemma rate (t : ℝ) (g : X → ComplexGL Q) {b : ℝ} (hb : ∀ x, bounded (g x) b) :
    T.bill (A.anchor X t) t g ≤ 2 * b / k :=
  T.bill_anchor_bound t g b (fun x => (hb x).1) (fun x => (hb x).2)

lemma display (a : Controls X Q) :
    dist (play T a) (play T 1) = T.bill (A.anchor X 0) 1 (panel a) := by
  rw [play_one,play,T.bill_eq]

lemma labelCost (h : ℝ) (f : X → Block) (hn : 0 ≤ h)
    (hf : ∀ x, (f x).det = 1) (hb : ∀ x, ‖f x‖ ≤ Real.exp h) :
    dist (play T (Q := Q) (fun x _ => f x)) (play T 1) ≤ 100 * (h/k + 1) := by
  rw [display]
  unfold panel
  simp only [block_const]
  rw [T.bill_right]
  apply (T.bill_ghost_dist _ 1 0 _).trans
  have dist : 2 * |(1 : ℝ) - 0| * √(2 * width (Fin 2)) ≤ 4 := by
    simp [width, -Real.sqrt_mul]
    have : √(2 * Real.log 2) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  apply (add_le_add (rate T 0 _ (fun i => bounded_prism (hf i) (hb i))) dist).trans
  have kp : 0 < k := by linarith [T.one_le_k]
  field_simp
  linarith [T.one_le_k]

lemma ghostCost (h : ℝ) (f : Q → Block) (hn : 0 ≤ h)
    (hf : ∀ q, (f q).det = 1) (hb : ∀ q, ‖f q‖ ≤ Real.exp h) :
    dist (play T (X := X) (fun _ => f)) (play T 1) ≤ 100 * (h/k + 1) := by
  rw [display]
  unfold panel
  rw [T.bill_const _ (A.anchor X 1)]
  apply (rate T 1 _ (fun _ => bounded_block _
    (fun q => bounded_prism (hf q) (hb q)))).trans
  have kp : 0 < k := by linarith [T.one_le_k]
  field_simp
  linarith [T.one_le_k]

lemma globalCost (h : ℝ) (f : Controls X Q) (hn : 0 ≤ h)
    (hf : valid f) (hb : ∀ x q, ‖f x q‖ ≤ Real.exp h) :
    dist (play T f) (play T 1) ≤ 100 * ((h+1)/k + √(width X)) := by
  rw [display]
  apply (T.bill_dist _ (A.anchor X 1) _ _).trans
  rw [A.dist_anchor]
  rw [mul_add (100 : ℝ)]
  apply add_le_add
  · apply (rate T 1 _ (fun x => bounded_block _
      (fun q => bounded_prism (hf x q) (hb x q)))).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith [T.one_le_k])
  · simp
    gcongr
    norm_num

open MatrixAction

private lemma anchor_switch :
    Switchable (A.anchor X 0) 0 id := by
  rw [← A.read_id X le_rfl]
  exact switchable_read _ le_rfl

lemma playback [LocalBound] : Lens k (max 1 (diskBound C₀)) (play T (X := X) (Q := Q)) where
  one_le := T.one_le_k
  budget := le_max_left ..
  left a b ha hb := by
    rw [play_one, play, panel_mul ha hb, T.turn_mul, play, play, (T.isometry_turn _).dist_eq]
  holo f hf hc hd := by
    obtain ⟨v,hv,hc⟩ := T.diskCenter 1 (reel f hf hc hd) (.const _ (A.anchor X 0))
      (fun _ => LocalBound.soft T (by norm_num) (by norm_num) anchor_switch)
    rw [wCenter_const] at hc
    exact ⟨v,hv,hc⟩
  global_bd := globalCost T
  label := labelCost T
  ghost := ghostCost T
  free f hf hu := by
    rw [play_one]
    apply T.turn_screen_const
    apply Uni.block
    intro q
    rw [Uni, prism_val (hf q)]
    exact hu q
  tiny r f hr _ hf hb hd := by
    let g (z : ℂ) (q : Q) := prism (f q z)
    have gv z (hz : z ∈ closedBall 0 1) q : (g z q).val = f q z :=
      prism_val (hf q z (mem_closedBall_zero_iff.mp hz))
    have gd q i j : DifferentiableOn ℂ (fun z => (g z q).val i j) (closedBall 0 1) := by
      apply DifferentiableOn.congr (f := fun z => f q z i j)
      · intro z hz
        exact (hd q z (mem_closedBall_zero_iff.mp hz) i j).differentiableWithinAt
      · intro z hz
        rw [gv z hz]
    have reel : HolomorphicDisk g := ⟨fun q i j => (gd q i j).continuousOn,
      fun q i j => (gd q i j).mono ball_subset_closedBall, fun z hz q => by
        rw [gv z hz, hf q z (mem_closedBall_zero_iff.mp hz)]⟩
    rw [display]
    apply le_trans _ (le_max_right ..)
    apply LocalBound.tiny_reel T (by norm_num) (by norm_num) anchor_switch reel _ hr
    intro z hz q i j
    rw [gv z hz]
    exact Matrix.norm_le_iff (by norm_num) |>.mp
      ((hb q z (mem_closedBall_zero_iff.mp hz)).trans (by norm_num)) i j

open Circuit in
private lemma snd {Y : Type} [Alphabet Y] :
    A.read Prod.snd 1 = A.anchor X 0 ⊠ A.anchor Y 1 := by
  change (A.readRay (fun p : X × Y => id p.2)) 1 = _
  rw [StateSpace.Proof.ray_right A (@id Y), Ray.pack_apply, StateSpace.Proof.ray_const,
    StateSpace.readRay_apply, A.read_id _ (by simp)]
  rfl

end Reflection

theorem HasComparison.of_estimates (g : HasTwist) [MatrixAction.LocalBound] : HasComparison := by
  obtain ⟨g⟩ := g
  intro C _
  refine ⟨toll g (max 1 (MatrixAction.diskBound C)), toll_ge _ (le_max_left ..), ?_⟩
  intro A k T n d X _ x hd hx lev
  exact Reflection.build T g n (Reflection.playback T) Reflection.snd hd hx lev

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist
