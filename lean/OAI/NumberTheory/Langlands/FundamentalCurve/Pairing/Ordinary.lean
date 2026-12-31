module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi.SquareLift
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Decompose
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Pay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.MeterCompare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Fresh

/-!
# Pricing lifts

Paper 3, lemmas around att:ordinary; Paper 2 fc:descent:ordinary and
billing argument of fc:pairing. Raw points have ordinary lifts priced
by their Mark norm squared, up to epsilon. Uniform raw charges (using
catalog) and transverse estimates hold at once.

Height prices a pencil by its stabilized pole, but we require the cost
bound simultaneously over *all* poses. We test readings with moving poses;
the passage to finite cost bounds is uniform because any co-diagonal
violation persists at every fixed lower dyadic power.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Forms Filter

variable {k : Type} [Field k] {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {B : CommAlgCat.{0} k}

/-- A uniform dyadic power pays at every pose. -/
theorem uniform_power {L : Type} [Ring L] [Algebra k L]
    {m : Meter k L} [m.Regular] (fee : L → ℝ) [m.Carries fee]
    {x : B} (hx : IsUnit x) (t : ℝ)
    {ι : Type*} (w : ι → ℝ) (val : ι → L)
    (h : ∀ p : ℕ → ι, ∃ r : Reading k L B, r.OK m ∧
      (∀ j, r.weight j = w (p j)) ∧ (∀ j, r.eval j x = val (p j)) ∧
      r.beta fee (Trop.pair k x) < t) :
    ∀ᶠ j : ℕ in atTop, ∀ i, fee (val i ^ (2 ^ j)) ≤ t * 2 ^ j * w i := by
  by_contra! bad
  choose k hk p hp using frequently_atTop.mp bad
  obtain ⟨r,hr,hw,he,ht⟩ := h p
  have hx : x ∈ r.denom := fun _ => hx.map _
  refine ht.not_ge (hr.lower_codiagonal (hr.tendsto_beta fee hx) t fun j => ?_)
  refine le_trans ?_ (hr.antitone_eval fee x j (hk j))
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (hr.pos _), hw, map_pow, he]
  exact (hp j).le

namespace Metering.Valid

variable [Points k] [NeZero n] {m : Metering K} (v : m.Valid)
include v

/-- A bound is an upper bound on both prices. -/
lemma pair_bound (fee : K.R → ℝ) (h : K.meter.Carries fee)
    {x} (hx : IsUnit x) {t} (hxt : K.Bound b x t) (p) :
    (K.reading b p).beta fee (Trop.pair k x) ≤ t := by
  have := v.regular
  have hr := v.reading b p
  refine (hr.beta_pair_le fee (fun _ => hx.map _)).trans
    (le_of_tendsto' (hr.tendsto_cost fee x) fun j => (div_le_iff₀ (hr.pos j)).mpr ?_)
  exact (h.le (hr.rat ..)).trans (hxt (p j))

lemma perp_height (p) {x : K.A b} (hx : IsUnit x) :
    (K.reading b p).beta m.perp (Trop.pair k x) =
      (K.reading b p).beta K.s.height (Trop.pair k x) := by
  have := v.regular
  have := v.transverse
  have := v.total
  let r := K.reading b p
  have hr : r.OK K.meter := v.reading b p
  have hx : x ∈ r.denom := fun _ => hx.map _
  refine tendsto_nhds_unique (hr.tendsto_beta m.perp hx)
    ((hr.tendsto_beta K.s.height hx).congr (fun j => ?_))
  unfold Reading.dyadic Reading.cost
  congr 2
  funext i
  rw [v.perp_eq (show K.s.Strict (r.eval i _) from v.strict ..)]

end Metering.Valid

namespace Panel

/-- Symbol in meromorphic terms from ordinary chart. -/
def term (F : Panel K b B) (d : Deco B) := Trop.map (F.cut ≫ d.mer).hom

variable {F : Panel K b B} {d : Deco B}

/-- Price a pencil via a dyadic power. -/
lemma cheap_of_bound_pow (h : K.Valid) {x} (hx : IsUnit x) {t} (ht : 0 < t)
    {j : ℕ} (hj : 0 < j) (hb : K.Bound b (x ^ j) (t * j)) :
    F.Cheap d (F.term d (Trop.pair k x)) t := by
  have htj : 0 < t * j := by positivity
  unfold Cheap term
  rw [Trop.map_pair, abs_of_nonneg (Trop.pair_nonneg ..)]
  rw [← mul_div_cancel_right₀ t (by positivity : (j : ℝ) ≠ 0)]
  exact Charges.pair (s := F.catalog) (p := t * j) (a := F.cut (x ^ j)) (b := 1) ⟨htj,(F.bound_cut ..).mpr hb⟩
      ⟨htj,(F.bound_one h).mono htj.le⟩ (isUnit_one.map _) hj (hx.map _) (by
        change d.mer.hom (F.cut.hom (x ^ j)) = d.mer.hom 1 * _
        rw [map_pow, map_pow, map_one, one_mul]
        rfl)

variable [Points k] {m : Metering K}

lemma cheap_pair [NeZero n] (v : m.Valid) {x : K.A b} (hx : IsUnit x) {t} (ht : 0 < t)
    (hb : ∀ p, (K.reading b p).beta K.s.height (Trop.pair k x) < t) :
    F.Cheap d (F.term d (Trop.pair k x)) t := by
  have := v.regular
  have := v.total
  obtain ⟨j,hj⟩ := (uniform_power (m := K.meter) K.s.height hx t
    (@Kit.weight _ _ n K) (fun i => K.eval b i x)
    (fun p => ⟨_,v.reading b p,fun _ => rfl,fun _ => rfl,hb p⟩)).exists
  apply cheap_of_bound_pow v.toValid hx ht (by positivity : (0:ℕ) < 2 ^ j)
  intro p
  rw [map_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact hj p

/-- Both estimates on an ordinary term. -/
structure Priced (F : Panel K b B) (d : Deco B) (m : Metering K)
    (D : Trop k (K.A b)) (t : ℝ) : Prop where
  cheap : F.Cheap d (F.term d D) t
  perp (p) : (K.reading b p).beta m.perp |D| ≤ t

namespace Priced

variable {D E : Trop k (K.A b)} {t u : ℝ}

lemma zero : F.Priced d m 0 0 :=
  ⟨by rw [map_zero]; exact .zero, fun p => by rw [abs_zero, map_zero]⟩

lemma le (h : F.Priced d m D t) (hE : |E| ≤ |D|) (ht : t ≤ u) : F.Priced d m E u :=
  ⟨Charges.le h.cheap (by unfold term; rw [← Trop.map_abs, ← Trop.map_abs]; exact Trop.map_mono _ hE) ht,
   fun p => le_trans (OrderHomClass.monotone _ hE) ((h.perp p).trans ht)⟩

lemma mono (h : F.Priced d m D t) (ht : t ≤ u) : F.Priced d m D u :=
  h.le le_rfl ht

lemma neg (h : F.Priced d m D t) : F.Priced d m (-D) t :=
  h.le (abs_neg _).le le_rfl

lemma add (h : F.Priced d m D t) (h' : F.Priced d m E u) :
    F.Priced d m (D + E) (t + u) where
  cheap := by rw [map_add]; exact h.cheap.add h'.cheap
  perp p := by
    apply le_trans (OrderHomClass.monotone _ (abs_add_le D E))
    rw [map_add]
    exact add_le_add (h.perp p) (h'.perp p)

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Trop k (K.A b)) (w : ι → ℝ)
    (h : ∀ i ∈ s, F.Priced d m (f i) (w i)) :
    F.Priced d m (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact .add (h _ (Finset.mem_insert_self ..)) (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

lemma smul_nonneg (h : F.Priced d m D t) {q : ℚ} (hq : 0 ≤ q) :
    F.Priced d m (q • D) (q * t) where
  cheap := by rw [map_smul]; exact h.cheap.smul_nonneg hq
  perp p := by
    have : |q • D| ≤ q • |D| := abs_le'.mpr
      ⟨smul_le_smul_of_nonneg_left (le_abs_self _) hq,
        by rw [← smul_neg]; exact smul_le_smul_of_nonneg_left (neg_le_abs _) hq⟩
    apply le_trans (OrderHomClass.monotone _ this)
    rw [map_rat_smul, Rat.smul_def]
    exact mul_le_mul_of_nonneg_left (h.perp p) (by exact_mod_cast hq)

lemma smul (h : F.Priced d m D t) (q : ℚ) :
    F.Priced d m (q • D) (|(q : ℝ)| * t) := by
  rw [← Rat.cast_abs]
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq]
    exact h.smul_nonneg hq
  rw [abs_of_nonpos hq, ← neg_neg (q • D), ← neg_smul]
  exact (h.smul_nonneg (neg_nonneg.mpr hq)).neg

end Priced

variable [NeZero n]

theorem priced_pair (v : m.Valid) {x : K.A b} (hx : IsUnit x) {t} (ht : 0 < t)
    (hb : ∀ p, (K.reading b p).beta K.s.height (Trop.pair k x) < t) :
    F.Priced d m (Trop.pair k x) t :=
  ⟨cheap_pair v hx ht hb, fun p => by
    rw [abs_of_nonneg (Trop.pair_nonneg ..), v.perp_height p hx]
    exact (hb p).le⟩

variable (F d) [Points.HeightAPI k] [Points.AccessAPI k]

/-- Ordinary pricing: a raw elliptic point admits an ordinary lift
priced up to epsilon at its squared mark norm. No definite vector
approximation needed here. -/
theorem ordinary (h : K.Fresh b) (v : m.Valid) (x : K.Raw b) {t}
    (ht : ‖(m.marking b).point x‖^2 < t) :
    ∃ D, Phi.Lift (K.total b x) D ∧ F.Priced d m D t := by
  obtain ⟨D,c,u,w,hD,hc,hu,hw,hb,he⟩ := h.coordinate (K.total b x)
  refine ⟨D,hD,?_⟩
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have b₀ (p) := v.pair_bound _ v.total hw hb p
  obtain ⟨s,hs,hst⟩ := exists_between ht
  have hs' : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  have hU : F.Priced d m (Trop.pair k u) (c * s) := by
    have := v.regular
    have : K.meter.Carries K.meter.height := v.total
    apply priced_pair v hu (by positivity)
    intro p
    let r := K.reading b p
    let β := r.beta K.meter.height
    have : Trop.pair k u - c • D ≤ Trop.pair k w :=
      (le_abs_self _).trans (by rwa [abs_sub_comm])
    have hβ := (OrderHomClass.monotone β this).trans (b₀ p)
    rw [map_sub, map_rat_smul, Rat.smul_def, sub_nonpos] at hβ
    have e : β D = r.q K.meter (K.total b x) := ((v.reading b p).q_lift hD).symm
    rw [e] at hβ
    exact hβ.trans_lt (mul_lt_mul_of_pos_left ((v.q_le p x).trans_lt hs) hc')
  have hw' : F.Priced d m (c • D - Trop.pair k u) (c * (t-s)) :=
    (priced_pair v hw (mul_pos hc' (sub_pos.mpr hst))
      (fun p => (b₀ p).trans_lt (mul_pos hc' (sub_pos.mpr hst)))).le
        (he.trans (le_abs_self _)) le_rfl
  have hfinal := (hw'.add hU).smul_nonneg (inv_nonneg.mpr hc.le)
  rwa [sub_add_cancel, ← mul_add, sub_add_cancel, Rat.cast_inv, inv_mul_cancel_left₀ hc'.ne',
     inv_smul_smul₀ hc.ne'] at hfinal

theorem tender (h : K.Fresh b) (v : m.Valid) (x : K.Raw b) {t}
    (ht : ‖(m.marking b).point x‖^2 < t) :
    F.Tender d (Phi.map F.cut (K.total b x)) t := by
  obtain ⟨D,hD,h⟩ := F.ordinary d h v x ht
  refine ⟨_,hD.map F.cut,?_⟩
  rw [← Trop.map_comp]
  exact h.cheap.charge

theorem constant (P : F.Packed d) (h : K.Fresh b) (v : m.Valid) (x : K.Raw b) :
    IsSymbol d (fun _ => Phi.map F.cut (K.total b x)) :=
  P.constant (F.tender d h v x (lt_add_one _))

end Panel

variable [Points k] [Points.HeightAPI k] [Points.AccessAPI k] [NeZero n]

/-- Pricing for ordinary lifts of tensors, at a cost arbitrarily close to mark norm. -/
theorem Panel.ordinary_tensor (F : Panel K b B) (d : Deco B) (h : K.Fresh b)
    {m : Metering K} (v : m.Valid) (x : K.TRaw b) {t} (ht : ‖(m.marking b).mark x‖ < t) :
    ∃ D, Phi.LiftOf (K.total b) x D ∧ F.Priced d m D t := by
  obtain ⟨n,r,x,s,rfl,hs,ht⟩ := decompose_tol _ _ ht
  choose D hD hp using fun i => F.ordinary d h v (x i) (t := s i ^ 2)
    (pow_lt_pow_left₀ (hs i) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0))
  refine ⟨∑ i, r i • D i, ?_, (Panel.Priced.sum _ _ _ (fun i _ => (hp i).smul (r i))).mono ht.le⟩
  apply Phi.LiftOf.sum
  exact fun i _ => .smul _ (.sq (hD i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
