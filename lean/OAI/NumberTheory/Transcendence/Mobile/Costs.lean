module

public import OAI.NumberTheory.Transcendence.Mobile.Clock
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
public import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

section Blocks

lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a

lemma small_elim {x : I → K} {y : J → K} (hx : VecSmall a x) (hy : VecSmall a y) :
    VecSmall a (Sum.elim x y) := by
  rintro (i | j)
  · exact hx _
  · exact hy _

lemma small_blocks {A : Matrix I U K} {B : Matrix I V K}
    {C : Matrix J U K} {D : Matrix J V K}
    (ha : MatSmall a A) (hb : MatSmall a B) (hc : MatSmall a C) (hd : MatSmall a D) :
    MatSmall a (Matrix.fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

lemma small_cols {A : Matrix I U K} {B : Matrix I V K}
    (ha : MatSmall a A) (hb : MatSmall a B) : MatSmall a (Matrix.fromCols A B) := by
  rintro _ (_|_)
  · exact ha _ _
  · exact hb _ _

lemma copied_kron [DecidableEq S] (A : Matrix (I × V) (I × U) K) :
    copied A =
      ((1 : Matrix S S K) ⊗ₖ A).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  ext; simp [copied, Matrix.one_apply, ite_mul]

variable [DecidableEq S]

lemma small_copied {A : Matrix (I × V) (I × U) K}
    (h : MatSmall a A) : MatSmall a (copied (S := S) A) := by
  intro i j
  rw [copied, of_apply]
  split
  · exact h _ _
  · exact small_z

lemma near_copied [Fintype S] [Fintype I] [Fintype U] [Fintype V]
    {A B : Matrix (I × V) (I × U) K}
    (h : Near a b A B) : Near (Fintype.card S * a) b (copied (S := S) A) (copied B) := by
  rw [copied_kron, copied_kron, ← zero_add b]
  exact (h.kronecker_left MatSmall.one).submatrix _ _

lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z

lemma small_sub_routed (p : Equiv.Perm S) {A B : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i - B i)) : MatSmall a (routed p A - routed p B) := by
  convert small_routed p h using 1
  ext i j; by_cases h : i.1 = p j.1 <;> simp [routed, h]

end Blocks

/-! ## Size -/

/-- A factor for archimedean overhead: one, or optionally zero
in the ultrametric case. -/
def Fee (K : Type) [NormedField K] (δ : ℝ) : Prop :=
  δ = 1 ∨ δ = 0 ∧ IsUltrametricDist K

lemma fee_one : Fee K 1 := .inl rfl

lemma Fee.nonneg (h : Fee K δ) : 0 ≤ δ := by rcases h with rfl|⟨rfl,-⟩ <;> norm_num

/-- Log scale covering the scan integer factors. -/
def padding (e : Layout) : ℝ := e.ℓ + 5*e.s + 2

lemma padding_ge (e : Layout) : e.ℓ ≤ e.padding := by
  unfold padding; linarith [e.one_le_s]

lemma padding_nonneg (e : Layout) : 0 ≤ e.padding :=
  le_trans (le_trans (by positivity) e.valid.ell_ge) e.padding_ge

lemma Fee.int (hδ : Fee K δ) {x : ℤ} (hx : ‖(x : ℝ)‖ ≤ exp a) :
    ‖(x : K)‖ ≤ exp (a * δ) := by
  rcases hδ with rfl | ⟨rfl,h⟩
  · rw [mul_one]
    exact le_trans (by simpa [Int.norm_eq_abs] using norm_zsmul_le x (1 : K)) hx
  · simpa using IsUltrametricDist.norm_intCast_le_one K x

lemma Fee.level (e : Layout) (hδ : Fee K δ) : ‖(e.n : K)‖ ≤ exp (e.padding * δ) := by
  rw [← Int.cast_natCast]
  apply hδ.int
  simpa using e.valid.n_le.trans (Real.exp_le_exp.mpr e.padding_ge)

lemma Fee.carry (hδ : Fee K δ) (m : e.Machine K) (b i s) :
    ‖m.scanCarry b i s‖ ≤ exp (e.padding * δ) := by
  rw [Machine.scanCarry, ← Int.cast_natCast, ← Int.cast_natCast e.n,
    ← Int.cast_mul, ← Int.cast_sub]
  apply hδ.int
  push_cast
  rw [sub_eq_add_neg]
  refine le_trans (norm_add_le_exp (a := e.ℓ) (b := e.ℓ + (5*e.s + 1)) ?_ ?_) ?_
  · rw [Real.norm_natCast]
    exact (Nat.cast_le.mpr (ZMod.val_lt _).le).trans e.valid.n_le
  · rw [norm_neg]
    exact norm_mul_le_exp (by simpa using e.valid.n_le) (carry_bound _)
  · rw [max_eq_right (by linarith [e.one_le_s])]
    unfold padding; exact le_of_eq (by ring_nf)

/-- Log entry cost expression for instructions coming from affine actions. -/
def toll (e : Layout) (a δ : ℝ) : ℝ :=
  e.deg * (a + e.padding * δ + Fintype.card e.JointIdx * δ)

lemma small_aff (hδ : Fee K δ) (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall (a + e.padding * δ) M) (hx : VecSmall (a + e.padding * δ) x) :
    MatSmall (e.toll a δ) (affMat e.deg M x) := by
  intro i j
  rw [toll, Real.exp_nat_mul]
  have hB := Real.one_le_exp (add_nonneg ha (mul_nonneg e.padding_nonneg hδ.nonneg))
  rcases hδ with rfl | ⟨rfl,h⟩
  · apply le_trans (norm_affMat_le hB hM hx _ _)
    conv_rhs => rw [Real.exp_add, mul_comm (exp _)]
    gcongr
    rw [mul_one]
    exact Real.add_one_le_exp _
  · rw [mul_zero (Fintype.card e.JointIdx : ℝ), add_zero]
    exact seminorm_affMat_nonarch_le (v := SeminormedRing.toRingSeminorm K)
      IsUltrametricDist.isNonarchimedean_norm (by simp) hB hM hx i j

lemma small_aff_plain (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall a M) (hx : VecSmall a x) :
    MatSmall (e.toll a 1) (affMat e.deg M x) :=
  have h : a ≤ a + e.padding * 1 := by simpa using e.padding_nonneg
  small_aff fee_one ha (hM.mono h) (hx.mono h)

lemma small_register (ha : 0 ≤ a) {M : Matrix e.B e.B K} (hM : MatSmall a M) :
    MatSmall (e.toll a 1) (registerMat e M) :=
  small_aff_plain ha (small_blocks hM .zero .zero (MatSmall.one.mono ha)) VecSmall.zero

lemma small_moveGauge (ha : 0 ≤ a) {D : GL e.B K} (h : GLBound a D) :
    MatSmall (e.toll a 1) (moveGauge D) := by
  rw [moveGauge, kron_as_routed]
  exact small_routed _ (fun _ => small_register ha h.mat)

lemma Gauge.Tame.small {g : e.Gauge K} (hg : g.Tame a) (ha : 0 ≤ a) :
    MatSmall (e.toll a 1) g.mat :=
  small_routed _ fun s => small_aff_plain ha
    (small_blocks (hg.linear s).mat .zero .zero (MatSmall.one.mono ha))
    (small_elim (hg.offset s) .zero)

structure Control.Small (ctl : e.Control K) (a : ℝ) : Prop where
  speed b i : VecSmall a (ctl.speed b i)
  pen : MatSmall a ctl.pen

lemma Control.Small.mono {ctl : e.Control K} (h : ctl.Small a) (ha : a ≤ b) :
    ctl.Small b :=
  ⟨fun _ _ => (h.speed _ _).mono ha, h.pen.mono ha⟩

namespace Machine

structure Small (m : e.Machine K) (a b : ℝ) : Prop where
  eta s : VecSmall a (m.η s)
  ctl : m.ctl.Small a
  move v i : MatSmall b (m.move v i)

lemma Small.mono (h : m.Small a b) {d} (ha : a ≤ c) (hb : b ≤ d) : m.Small c d :=
  ⟨fun _ => (h.eta _).mono ha, h.ctl.mono ha, fun _ _ => (h.move _ _).mono hb⟩

def OpBound (m : e.Machine K) (a : ℝ) : Prop :=
  ∀ i, MatSmall a (m.op i)

lemma Small.ops (h : m.Small a b) (hδ : Fee K δ) (ha : 0 ≤ a)
    (hcost : e.toll a δ ≤ c) (hb : b ≤ c) :
    m.OpBound c := by
  have ha' : a ≤ a + e.padding * δ :=
    le_add_of_nonneg_right (mul_nonneg e.padding_nonneg hδ.nonneg)
  have one {X : Type} [DecidableEq X] :
      MatSmall (a + e.padding * δ) (1 : Matrix X X K) :=
    MatSmall.one.mono (ha.trans ha')
  intro o
  cases o with
  | step => rw [op]; exact (small_copied (h.move _ _)).mono hb
  | write =>
    rw [op]; unfold writeMat
    exact small_routed _ (fun _ => (small_aff hδ ha
      (small_blocks one (small_cols .zero (h.ctl.pen.mono ha')) .zero one) .zero).mono hcost)
  | pulse =>
    rw [op]; unfold shiftMat
    exact small_routed _ (fun _ => (small_aff hδ ha one
      (small_elim (((h.eta _).signed _).mono ha') .zero)).mono hcost)
  | scan v i =>
    have hM : MatSmall (a + e.padding * δ) (m.scanM v i) := by
      intro x y
      rw [scanM, of_apply]
      split
      · exact norm_mul_le_exp (h.ctl.speed v i x) (hδ.level e)
      · exact small_z
    rw [op]; unfold scanMat readMat
    refine small_routed _ (fun s => (small_aff hδ ha
      (small_blocks one .zero hM one) (small_elim .zero ?_)).mono hcost)
    rw [add_comm]
    exact (h.ctl.speed v i).smul (hδ.carry _ _ _ _)

lemma OpBound.full (h : m.OpBound a) (hδ : Fee K δ) :
    MatSmall (e.recipe.length * (a + log (Fintype.card e.Full) * δ)) m.full := by
  rcases hδ with rfl | ⟨rfl,hu⟩
  · rw [mul_one]
    exact MatSmall.list_prod (fun _ _ => h _)
  · rw [mul_zero, add_zero]
    exact MatSmall.list_prod_ultra (fun _ _ => h _)

end Machine

/-! ## Perturbations -/

lemma shift_sub {x y : e.B → K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : VecSmall a x) (hxy : VecSmall (-b) (y - x)) :
    MatSmall (e.deg * (a+3) - b) (shiftMat x - shiftMat y) := by
  have hy : VecSmall (a+1) y := by
    simpa [max_eq_right (show -b ≤ a by linarith)] using hxy.add hx
  have hB := Real.one_le_exp (show 0 ≤ a+2 by linarith)
  have aux {z : e.B → K} (hz : VecSmall (a+1) z) (i : e.JointIdx) :
      (∑ j, ‖(1 : Matrix e.JointIdx e.JointIdx K) i j‖) +
        ‖Sum.elim z (0 : e.Memory → K) i‖ ≤ exp (a+2) := by
    apply le_trans (add_le_add le_rfl (small_elim hz .zero i))
    simp only [Matrix.one_apply, apply_ite norm, norm_one, norm_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_nonneg (a+1))
    rw [← Real.exp_add, add_assoc] at h
    norm_num at h
    linarith [Real.one_le_exp (show 0 ≤ a+1 by linarith)]

  intro i j
  rw [Matrix.sub_apply, norm_sub_rev, shiftMat, shiftMat]
  refine le_trans (norm_affMat_sub_le_of_sum hB (Real.exp_nonneg (-b)) (aux hy)
    (aux (hx.mono (by linarith))) ?_ i j) ?_
  · rintro (k|k)
    · simpa using hxy k
    · simpa using Real.exp_nonneg (-b)
  · rw [show (e.deg:ℝ) * (a+3) - b = (e.deg + e.deg * (a+2)) + -b by ring,
      Real.exp_add _ (-b), Real.exp_add (e.deg:ℝ), Real.exp_nat_mul]
    gcongr
    · linarith [Real.add_one_le_exp (e.deg:ℝ)]
    · omega

namespace Machine

/-- Instructionwise approximation. -/
def Approx (r p : ℝ) (m m' : e.Machine K) : Prop :=
  ∀ i, Near r (-p) (m.op i) (m'.op i)

variable {r p r' p' : ℝ}

lemma Approx.symm (h : Approx r p m m') : Approx r p m' m :=
  fun i => (h i).symm

lemma Approx.mono (h : Approx r p m m') (hr : r ≤ r') (hp : p' ≤ p) :
    Approx r' p' m m' :=
  fun i => (h i).mono hr (neg_le_neg hp)

lemma Approx.trans (h : Approx r p m m') {m''} (h' : Approx r' p' m' m'')
    {r'' p''} (hr : r + r' ≤ r'') (hp : p'' + 1 ≤ p) (hp' : p'' + 1 ≤ p') :
    Approx r'' p'' m m'' :=
  fun i => ((h i).trans (h' i)).mono hr (by
    rw [← max_add_add_right]; apply max_le <;> linarith)

end Machine

/-- Base rank allowance in absolute units. -/
def dust (e : Layout) : ℝ := e.rankRatio * Fintype.card e.Full

lemma dust_nonneg (e : Layout) : 0 ≤ e.dust := by
  unfold dust Config.rankRatio; positivity

lemma dust_eq (e : Layout) :
    e.dust = Fintype.card e.Slot * (e.moveRank e.B e.J) := by
  rw [dust, Config.moveRank]
  change _ = _ * (_ * (Fintype.card (e.J × e.MonIdx) : ℝ))
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

namespace Machine
variable {p : ℝ}

lemma approx_of_shift
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hs : ∀ s v, MatSmall (-p) (shiftMat (signed v (m.η s)) - shiftMat (signed v (m'.η s)))) :
    Approx e.dust p m m' := by
  cases m; cases m'
  dsimp only at hl hh hr hc
  subst_vars
  intro o
  cases o with
  | step =>
    rw [op, op, dust_eq]
    exact near_copied (hm _ _)
  | write => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | scan => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | pulse =>
    rw [op, op]
    refine (small_sub_routed _ ?_).near.mono e.dust_nonneg le_rfl
    exact fun _ => hs _ _

lemma approx_move
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl) (he : m.η = m'.η)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i)) :
    Approx e.dust p m m' :=
  approx_of_shift hl hh hr hc hm fun s v => by rw [he, sub_self]; exact MatSmall.zero

lemma approx
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hx : ∀ s, VecSmall a (m.η s)) (he : ∀ s, VecSmall (-b) (m'.η s - m.η s))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcst : p + e.deg * (a+3) ≤ b) :
    Approx e.dust p m m' := by
  refine approx_of_shift hl hh hr hc hm fun s v =>
    (shift_sub ha hb ((hx s).signed v) ?_).mono (by linarith)
  have h : signed v (-m.η s) = - signed v (m.η s) := by cases v <;> rfl
  simpa [sub_eq_add_neg, signed_add, h] using (he s).signed v

end Machine

/-- Move perturbation for a bridge, after crossing. -/
lemma near_pushMove
    {p : Bool → Equiv.Perm e.J} {D : Bool → GL e.B K} {v : Bool}
    {A B : e.MoveMat K}
    (h : MatSmall (-b) (moveGauge (D (!v)) * A - reindexed p v B * moveGauge (D v)))
    (hD : GLBound a (D v)) (ha : 0 ≤ a)
    (hc : c + e.toll a 1 + log (Fintype.card (e.J × e.MonIdx)) ≤ b) :
    Near (e.moveRank e.B e.J) (-c) (pushMove p D v A) B := by
  have hs : MatSmall (-c) (reindexed p v (pushMove p D v A) - reindexed p v B) := by
    rw [pushMove_comm p D] at h
    have := (h.mul (small_moveGauge ha hD.inv)).mono
      (show _ ≤ -c by linarith)
    rw [← Matrix.sub_mul, Matrix.mul_assoc, ← moveGauge_mul, mul_inv_cancel,
      moveGauge_one, Matrix.mul_one] at this
    exact this
  refine (MatSmall.near ?_).mono (by unfold Config.moveRank Config.rankRatio; positivity) le_rfl
  rintro ⟨i,k⟩ ⟨j,l⟩
  obtain ⟨i,rfl⟩ := (p (!v)).surjective i
  obtain ⟨j,rfl⟩ := (p v).surjective j
  exact hs (i,k) (j,l)

end OAI.NumberTheory.Transcendence.Mobile.Layout
