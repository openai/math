module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tracks
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Scene
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Calibrating a detector

Use an ordinary filter of all clock readings receding to infinity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands.Word Real _root_.Filter Topology

structure Clock where
  M : ℝ
  one : 1 ≤ M
  n : ℕ
  b : ℕ
  bn : b ≤ n
  large : M + log n ^ 2 ≤ b
  L : ℝ
  pos : 0 ≤ L
  cheap : M * L ≤ b

def future : Filter Clock := comap Clock.M atTop

namespace Clock

open ArithmeticGeometry.Langlands

variable (t : Clock)

lemma big : t.M ≤ t.b := by linarith [t.large, sq_nonneg (log t.n)]

lemma b1 : (1:ℝ) ≤ t.b := t.one.trans t.big

lemma n1 : (1:ℝ) ≤ t.n := t.b1.trans (by exact_mod_cast t.bn)

lemma M_limit : Tendsto M future atTop := tendsto_comap

lemma b_limit : Tendsto (fun t : Clock => (t.b:ℝ)) future atTop :=
  tendsto_atTop_mono big M_limit

lemma n_limit : Tendsto (fun t : Clock => (t.n:ℝ)) future atTop :=
  tendsto_atTop_mono (fun t => by exact_mod_cast t.bn) b_limit

lemma next : Tendsto n future atTop := tendsto_natCast_atTop_iff.mp n_limit

def eta : ℝ := (t.n:ℝ)⁻¹ ^ 3

lemma eta_pos : 0 < t.eta := by have := t.n1; unfold eta; positivity

lemma eta_le : t.eta ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ t.n1)

lemma tiny : ∀ᶠ t in future, Vertical.err t.n ≤ t.eta^8 := by
  have l : Tendsto (fun t : Clock => log t.n) future atTop :=
    tendsto_log_atTop.comp n_limit
  filter_upwards [l.eventually (eventually_ge_atTop 24)] with t h
  rw [Vertical.err, ← le_log_iff_exp_le (pow_pos t.eta_pos _), eta, log_pow, log_pow, log_inv]
  push_cast
  nlinarith

lemma eta_limit : Tendsto eta future (𝓝 0) := by
  unfold eta
  simpa using (n_limit.inv_tendsto_atTop).pow 3

lemma err_limit : Tendsto (fun t : Clock => Vertical.err t.n) future (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => (exp_pos _).le) tiny
    (by simpa using eta_limit.pow 8)

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]

variable (K) in
def rate : ℝ := (t.b * bps K)⁻¹

lemma rate_pos : 0 < t.rate K := by
  have := t.b1
  exact inv_pos.mpr (mul_pos (by positivity) bps_pos)

lemma unit : t.rate K * (t.b * bps K) = 1 :=
  inv_mul_cancel₀ (mul_pos (zero_lt_one.trans_le t.b1) bps_pos).ne'

lemma rate_limit : Tendsto (fun t : Clock => t.rate K) future (𝓝 0) :=
  (b_limit.atTop_mul_const bps_pos).inv_tendsto_atTop

variable (K) in
def Flat (f : Clock → ℝ) : Prop :=
  Tendsto (fun t => t.rate K * f t) future (𝓝 0)

namespace Flat

variable {f g : Clock → ℝ}

lemma const (a : ℝ) : Flat K (fun _ => a) := by
  simpa [Flat] using rate_limit (K := K) |>.mul_const a

lemma add (h : Flat K f) (i : Flat K g) : Flat K (fun t => f t + g t) := by
  simpa [Flat, mul_add] using Tendsto.add h i

lemma mul (a : ℝ) (h : Flat K f) : Flat K (fun t => a * f t) := by
  unfold Flat
  simp_rw [mul_left_comm _ a]
  simpa using Tendsto.const_mul a h

lemma mono (hn : 0 ≤ f) (hle : f ≤ g) (h : Flat K g) : Flat K f :=
  squeeze_zero (fun _ => mul_nonneg (rate_pos _).le (hn _))
    (fun _ => mul_le_mul_of_nonneg_left (hle _) (rate_pos _).le) h

lemma root (h : Flat K f) : Flat K (fun t => √(f t * (t.b * bps K))) := by
  have u : Tendsto (fun t => √(t.rate K * f t)) future (𝓝 0) := by
    simpa using Tendsto.sqrt h
  refine u.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← sqrt_sq (rate_pos t).le, ← sqrt_mul (sq_nonneg _), sqrt_sq (rate_pos t).le]
  congr 1
  linear_combination - t.rate K * f t * t.unit (K := K)

lemma budget : Flat K Clock.L := by
  refine mono pos (g := fun t => t.b / t.M) (fun t =>
    (le_div_iff₀' (zero_lt_one.trans_le t.one)).mpr t.cheap) ?_
  have u := (M_limit.atTop_mul_const (bps_pos (K := K))).inv_tendsto_atTop
  refine u.congr' (Eventually.of_forall fun t => ?_)
  have := t.b1
  have := t.one
  have := bps_pos (K := K)
  simp only [rate, Pi.inv_apply]
  field_simp

lemma log_depth : Flat K (fun t => log t.n) := by
  refine mono (fun t => log_nonneg t.n1) (g := fun t => √( (bps K)⁻¹ * (t.b*bps K))) ?_
    ((const _).root)
  intro t
  dsimp only
  apply le_sqrt_of_sq_le
  rw [mul_left_comm, inv_mul_cancel₀ bps_pos.ne', mul_one]
  linarith [t.large, t.one]

lemma log_width (R : Rows G K) : Flat K (fun t => log (1+width R t.n)) := by
  have := bps_pos (K := K)
  let a := Fintype.card R.ι * bps K
  have : 0 ≤ a := by unfold a; positivity
  refine mono (fun t => log_nonneg (by unfold width; exact le_add_of_nonneg_right (by positivity)))
    ?_ ((const (log (1+a))).add log_depth)
  intro t
  have := t.n1
  dsimp only
  rw [← log_mul (by positivity) (by positivity), width]
  apply log_le_log (by positivity)
  unfold a
  linarith

end Flat

lemma Flat.small {f : Clock → ℝ} (h : Flat K f) {ε} (he : 0 < ε) :
    ∀ᶠ t in future, t.rate K * f t ≤ ε :=
  Tendsto.eventually h (ge_mem_nhds he)

variable (c : Codec E K) (R : Rows G K)

lemma lane_fee (T : ℝ) : Flat K (fun t => laneFee c R T t.b t.n) :=
  have h : Flat K (fun t => bitsFee c R t.n) :=
    .add (.add (.add (.const _) (.log_width R)) (.const _)) (.const _)
  .mul _ (.add h (.root h))

lemma good_fee : Flat K (fun t => goodFee c t.L) :=
  .add (.mul _ (.add (.const _) .budget)) (.const _)

lemma repair_fee (U : ℝ) :
    Flat K (fun t => √(200 * (1+2*(absDegree K * (U*(1+t.L)))) * (t.b*bps K))) :=
  .root (.mul _ (.add (.const _) (.mul _ (.mul _ (.mul _ (.add (.const _) .budget))))))

lemma bits (d : ℕ) {ε} (he : 0 < ε) :
    ∀ᶠ t in future, d < t.b ∧ 1 - ε ≤ t.rate K * ((t.b - d : ℕ) * bps K) := by
  filter_upwards [b_limit.eventually (eventually_gt_atTop (d : ℝ)),
    (Flat.const (d * bps K) (K := K)).small he] with t h a
  have hd : d < t.b := by exact_mod_cast h
  refine ⟨hd, ?_⟩
  rw [Nat.cast_sub hd.le, sub_mul, mul_sub, t.unit]
  exact sub_le_sub_left a _

lemma cap : ∀ᶠ t in future, √(t.rate K * width R t.n) ≤ t.n := by
  filter_upwards [(Flat.const (Fintype.card R.ι * bps K) (K := K)).small zero_lt_one] with t ht
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  unfold width
  linear_combination (t.n:ℝ) * ht + (t.n:ℝ) * t.n1

lemma eta_once : Tendsto (fun t => eta t * t.n) future (𝓝 0) := by
  have h : Tendsto (fun t : Clock => (t.n:ℝ)⁻¹ ^ 2) future (𝓝 0) := by
    simpa using n_limit.inv_tendsto_atTop.pow 2
  refine h.congr' (Eventually.of_forall fun t => ?_)
  have := t.n1
  simp only [eta]
  field_simp

lemma eta_twice : Tendsto (fun t => eta t * t.n * t.n) future (𝓝 0) := by
  refine (n_limit.inv_tendsto_atTop).congr' (Eventually.of_forall fun t => ?_)
  have := t.n1
  simp only [eta, Pi.inv_apply]
  field_simp

open Panel

theorem ready {k F ε T} (frame : FrameRule c R k F) (he : 0 < ε)
    (hT : 0 ≤ T) (cross : Tile.Cross.{0} T) :
    ∀ᶠ t in future,
    ∀ {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
      (P : Panel (Tape R t.n) C D), P.rate = t.rate K → P.Sparse →
      Ready c R P k t.b t.L ε t.n t.eta := by
  filter_upwards [cap R,
    (eta_limit.pow 4).eventually (ge_mem_nhds (a := ε) (by simpa)),
    (eta_once.const_mul evalConst).eventually (ge_mem_nhds (a := ε) (by simpa)),
    (eta_twice.const_mul (2001 * evalConst)).eventually (ge_mem_nhds (a := ε) (by simpa)),
    (((rate_limit (K := K)).sqrt.add eta_once).const_mul F).eventually
      (ge_mem_nhds (a := ε) (by simpa)),
    (lane_fee c R T).small he, (good_fee c).small he,
    (Flat.const (K := K) (log c.carry)).small he]
    with t cap tiny copy toll support l g carry C D _ _ _ _ _ P rate sparse
  exact {
    sparse := sparse
    unit := rate.symm ▸ t.unit
    cap := by rwa [Cap, rate]
    bn := t.bn
    L0 := t.pos
    pos := he
    one := t.n1
    eta := t.eta_pos
    eta_one := t.eta_le
    small := tiny
    copy := by simpa only [mul_assoc] using copy
    toll := by simpa only [mul_assoc] using toll
    frame := ⟨F, frame, rate.symm ▸ support⟩
    lanes := ⟨T, hT, cross, rate.symm ▸ l⟩
    cheap := rate.symm ▸ g
    carry := rate.symm ▸ carry
  }

lemma window_fee (d : ℝ) {ε} (he : 0 < ε) :
    ∀ᶠ t in future, Vertical.err t.n + d * (1/t.M) ≤ ε :=
  (err_limit.add ((tendsto_const_nhds.div_atTop M_limit).const_mul d)).eventually
    (ge_mem_nhds (by simpa))

end Clock
end OAI.NumberTheory.Langlands.WeightMonodromy.LT
