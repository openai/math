module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Energy
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Account

/-!
# Stencil bend construction

Profiles and energy propagation premisses. Fees on a prefix come
in modes, specifying a time (divisor t), a guard weight p, and a
bonus v (additive in the chain slots).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set

lemma receipt_le_iff {s : Set Angle} {e : ChargeFn} {x} (hx : x.1 ∈ s) (c : ℝ) :
    receipt s e x ≤ c ↔ e (x.1,radius x) ≤ radius x * c := by
  rw [← mul_receipt (e := e) hx,mul_le_mul_iff_right₀ (radius_pos x)]

namespace Job

def capR (J : Job) (g : ChargeFn) : ChargeFn :=
  {y | y.2 < 2*J.Q}.indicator g

lemma capR_nn (J : Job) {g : ChargeFn} (hn : ∀ y, 0 ≤ g y) (y) : 0 ≤ J.capR g y :=
  indicator_nonneg (fun z _ => hn z) y

lemma capR_at {J : Job} {y : Angle × ℝ} (h : y.2 < 2*J.Q) (g) :
    J.capR g y = g y := indicator_of_mem (show y ∈ {y | y.2 < _} from h) _

lemma capR_sound (J : Job) {g : ChargeFn} (hc : Continuous g) (hn : ∀ y, 0 ≤ g y)
    (hv : ∀ a ∈ J.cone, ∀ r : ℝ, |r| ≤ J.bottom → g (a,r) ≤ 0) : SoundFee J (J.capR g) where
  shape := ⟨g,hc,_,isOpen_lt continuous_snd continuous_const,rfl⟩
  nonneg := J.capR_nn hn
  radial {a r} ha hr h := by

    have m : (a,r) ∈ {y | y.2 < 2*J.Q} := by_contra fun k => h (indicator_of_notMem k _)
    change r < 2*J.Q at m
    rw [capR_at (by exact m)] at h
    refine ⟨le_of_not_gt fun b => h ?_,by linarith [J.Qpos]⟩
    exact le_antisymm (hv a ha r ((abs_of_nonneg hr).trans_le b.le)) (hn _)

end Job

namespace Stencil

variable {J : Job} (P : Stencil J)

def offer (p : ℝ) (s : Spot) (v : ℝ) (i : P.points) (a : Angle) (r : ℝ) :=
  P.bar J.angle p s i r (r*a.2) 0 + v*i.val

def pot (t p : ℝ) (s : Spot) (v : ℝ) : ChargeFn :=
  J.capR (fun y => (P.env fun i => P.offer p s v i y.1 y.2)/t)

variable {t p : ℝ} {s : Spot} {v : ℝ}

lemma pot_nn (ht : 0 < t) (p s v y) : 0 ≤ P.pot t p s v y :=
  J.capR_nn (fun _ => div_nonneg (P.env_nn _) ht.le) _

lemma pot_sound (ht : 0 < t) (hp : p ≤ P.M) (hs : J.Fit s) (hv : v ≤ J.H) :
    SoundFee J (P.pot t p s v) := by
  apply Job.capR_sound
  · apply Continuous.div_const
    apply P.continuous_env
    intro i
    unfold offer bar guard dev line
    fun_prop
  · exact fun _ => div_nonneg (P.env_nn _) ht.le

  · intro a ha r hr
    have hw : |r*a.2| ≤ J.bottom := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ha.2)).trans hr
    apply div_nonpos_of_nonpos_of_nonneg _ ht.le
    apply P.env_le le_rfl
    intro i
    exact (add_le_add le_rfl (P.charge i hv)).trans
      (P.bar_low hs J.angle_pos.le hp i hr hw (by simpa using J.bottom_pos.le)).le

lemma pot_le (ht : 0 < t) {a r} {c : ℝ} (hn : 0 ≤ c)
    (h : r < 2*J.Q → ∀ i, P.offer p s v i a r ≤ t*c) :
    P.pot t p s v (a,r) ≤ c := by
  unfold pot Job.capR
  apply indicator_apply_le' _ (fun _ => hn)
  intro hr
  exact (div_le_iff₀' ht).mpr (P.env_le (mul_nonneg ht.le hn) (h hr))

lemma offer_le (ht : 0 < t) {r} (hr : r < 2*J.Q) (p s v i a) :
    P.offer p s v i a r ≤ t * P.pot t p s v (a,r) := by
  rw [pot,Job.capR_at (by exact hr),mul_div_cancel₀ _ ht.ne']
  exact P.le_env (fun i => P.offer p s v i a r) i

lemma step (ht : 0 < t) (hp : 0 ≤ p) {u k v' v''}
    (h : s.Adds u k) (hv : v'' = v + v') (S T U) :
    PaysStep S T U (P.pot t p s v) (P.pot t p u v') (P.pot t p k v'') := by
  intro a _ b _ c _ x y z hx hy _ eq ew
  apply P.pot_le ht (add_nonneg (P.pot_nn ht ..) (P.pot_nn ht ..))
  intro hz i
  rw [mul_add]
  apply le_trans _ (add_le_add
    (P.offer_le ht (by linarith) p s v i a)
    (P.offer_le ht (by linarith) p u v' i b))
  unfold offer
  rw [hv,add_mul,add_add_add_comm _ (v * _),← ew,← eq]
  apply add_le_add _ le_rfl
  simpa using P.bar_add h J.angle hp i x (x*a.2) 0 y (y*b.2) 0

/-- Input profile, viewed on its own sector. -/
def radial (s : Spot) : ChargeFn := J.capR (fun y => P.G s 0 y.2)
def u (s : Spot) : Image := receipt (J.zone s) (P.radial s)

lemma u_scoped (hs : J.Leaf s) : Scoped J (J.zone s) (P.u s) := by
  refine SoundFee.scoped_receipt ?_ hs.sec
  exact J.capR_sound ((P.continuous_G ..).comp continuous_snd) (fun _ => P.G_nn ..)
    (fun _ _ _ h => (P.G_bottom hs.toFit J.Hpos.le h).le)


lemma u_at {z : Xi} (hz : z.1 ∈ J.zone s) (hr : radius z < 2*J.Q) :
    radius z * P.u s z = P.G s 0 (radius z) := by
  rw [u,mul_receipt hz,radial,Job.capR_at (by exact hr)]

lemma u_left : Scoped J J.anchor (P.u J.left) := by
  rw [← J.zone_left]
  exact P.u_scoped J.leaf_left

lemma u_right : Scoped J J.drive (P.u J.right) := P.u_scoped J.leaf_right

lemma initial_prior {z : Xi} (hz : J.initial z ≠ 0) :
    J.initial z = J.prior ∧ J.α < radius z ∧ radius z < 2*J.Q ∧
      radius z * J.initial z ≤ J.E := by
  have b : z ∈ J.anchor ×ˢ J.band J.α :=
    by_contra fun k => hz (indicator_of_notMem k (fun _ => J.prior))
  have e : J.initial z = J.prior := indicator_of_mem b (fun _ => J.prior)
  obtain ⟨lo,hi⟩ : J.α < radius z ∧ radius z < J.α * J.Q := (J.band_mem J.αpos).mp b.2
  refine ⟨e,lo,hi.trans (mul_lt_mul_of_pos_right (by linarith [J.αle]) J.Qpos),?_⟩
  rw [e]
  apply (mul_le_mul_of_nonneg_right hi.le J.prior_nonneg).trans
  rw [mul_right_comm,Job.prior,mul_div_cancel₀ _ J.αpos.ne']
  exact mul_le_mul_of_nonneg_right J.gap.le J.Qpos.le


lemma u_start (z) : (1-J.τ) * J.initial z ≤ P.u J.left z := by
  apply (mul_le_of_le_one_left (J.initial_scoped.nonneg z)
    (sub_le_self 1 J.τpos.le)).trans
  by_cases h : J.initial z = 0
  · exact h.trans_le (P.u_left.nonneg z)
  obtain ⟨_,lo,hi,e⟩ := initial_prior h
  have b : z.1 ∈ J.zone J.left := by rw [J.zone_left]; exact J.initial_scoped.angle h
  apply le_of_mul_le_mul_left _ (radius_pos z)
  rw [P.u_at b hi]
  exact e.trans (P.G_prior J.fit_left lo.le _)

def padFee (v : ℝ) : ChargeFn := fun y => P.pad v y.2 (y.2*y.1.2)

def out (v : ℝ) := receipt J.home (P.padFee v)

lemma out_scoped (v) : Scoped J J.home (P.out v) := by
  refine SoundFee.scoped_receipt ⟨⟨_,P.continuous_pad continuous_snd
    (continuous_snd.mul (continuous_snd.comp continuous_fst)) v,_,
    isOpen_univ,by rw [indicator_univ]; rfl⟩,
    fun _ => P.pad_nn ..,?_⟩ J.home_sec
  intro a r _ _ h
  have hp : 0 < P.pad v r (r*a.2) := (P.pad_nn ..).lt_of_ne (Ne.symm h)
  obtain ⟨lo,hi,_⟩ := P.pad_support hp
  exact ⟨J.bottom_le.trans (J.αle.trans lo.le), by linarith [J.Qpos]⟩

lemma out_pick {z} (hz : P.out v z ≠ 0) :
    ∃ i, P.Near J.last i (radius z) ∧
      radius z * P.out v z ≤ P.line J.last i (radius z) + v*i.val ∧
      z ∈ J.home ×ˢ J.target ∧ radius z < 2*J.Q := by
  have a := (P.out_scoped v).angle hz
  have e : radius z * P.out v z = P.pad v (radius z) (radius z*z.1.2) :=
    mul_receipt (e := P.padFee v) a
  have h := mul_pos (radius_pos z) (((P.out_scoped v).nonneg z).lt_of_ne (Ne.symm hz))
  obtain ⟨i,b,_,_,n⟩ := P.pad_peak (h.trans_eq e)
  exact ⟨i,n,e.trans_le b,⟨a,n.target⟩,n.lt.trans
    (mul_lt_mul_of_pos_right (by simp [Job.last]) J.Qpos)⟩

lemma out_mono (z) : P.out 0 z ≤ P.out J.T z := by
  by_cases a : z.1 ∈ J.home
  · apply le_of_mul_le_mul_left _ (radius_pos z)
    rw [out,out,mul_receipt a,mul_receipt a]
    exact P.pad_v J.Tpos.le ..
  · rw [(P.out_scoped 0).van a,(P.out_scoped J.T).van a]


lemma out_gain (z) :
    |P.out J.T z - P.out 0 z| ≤ rect J.home (J.band 1) J.b z := by
  rw [abs_of_nonneg (sub_nonneg.mpr (P.out_mono z))]
  by_cases hz : P.out J.T z = 0
  · rw [hz]
    exact (sub_nonpos.mpr ((P.out_scoped _).nonneg _)).trans
      (indicator_nonneg (f := fun _ => J.b) (fun _ _ => J.bpos.le) z)
  obtain ⟨_,_,_,⟨a,b⟩,_⟩ := P.out_pick hz
  have e : z ∈ J.home ×ˢ J.band 1 := ⟨a,J.target_band b⟩
  rw [rect,indicator_of_mem e]
  apply le_of_mul_le_mul_left _ (radius_pos z)
  rw [mul_sub,mul_comm _ J.b]
  have h := mul_pos (radius_pos z) (((P.out_scoped J.T).nonneg z).lt_of_ne (Ne.symm hz))
  simp only [out,mul_receipt a,padFee] at h ⊢
  exact pad_gain h

def bend : Bend J where
  τ := J.τ
  uA := P.u J.left
  uB := P.u J.right
  zA := J.τ⁻¹ • (P.u J.left - (1-J.τ) • J.initial)
  zB := J.τ⁻¹ • P.u J.right
  zout := receipt J.home (P.pot J.τ 0 J.last (-J.debit))
  pad := P.out 0
  plus := P.out J.T

lemma debit_le (J : Job) : -J.debit ≤ J.H :=
  (neg_nonpos.mpr J.debit_nonneg).trans J.Hpos.le

theorem valid : P.bend.Valid where
  time := ⟨J.τpos.le,J.τle⟩
  zA := by
    have h := J.initial_scoped.smul (sub_nonneg.mpr J.τle)
    exact (P.u_left.smaller (P.u_left.meas.sub h.meas)
      (fun z => sub_nonneg.mpr (P.u_start z))
      (fun z => sub_le_self _ (h.nonneg z))).smul (inv_nonneg.mpr J.τpos.le)
  zB := P.u_right.smul (inv_nonneg.mpr J.τpos.le)
  zout := (P.pot_sound J.τpos P.Mpos.le J.fit_last (debit_le J)).scoped_receipt J.home_sec
  chordA := by
    dsimp [bend]
    rw [smul_smul,mul_inv_cancel₀ J.τpos.ne',one_smul,add_sub_cancel]
  chordB := by
    dsimp [bend]
    rw [smul_smul,mul_inv_cancel₀ J.τpos.ne',one_smul]
  pad := P.out_scoped 0
  plus := P.out_scoped J.T
  gain := P.out_gain

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
