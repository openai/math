module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Production
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Peak
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Bounds
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Tight
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Leaf
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Branch
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall.Tactic
import OAI.NumberTheory.Langlands.WeightMonodromy.Cover

/-!
# Delivery from pulse trees
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree

open Analysis.Langlands

open NumberField MT Chain
open Real hiding Angle

open Filter

lemma ample : ∀ᶠ R in atTop, Ample R := by
  obtain ⟨c, hc, cover⟩ := exists_okmod_cover
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (A^4)),
    (isLittleO_pow_log_id_atTop (n := 100)).bound zero_lt_one,
    eventually_ge_atTop Square.area⁻¹, eventually_ge_atTop c] with R big jump area rc
  have hR : 0 < R := zero_lt_one.trans_le (hc.trans rc)
  refine ⟨big, ?_, area, ?_⟩
  · change ‖log R ^ 100‖ ≤ 1 * ‖R‖ at jump
    rw [one_mul, Real.norm_of_nonneg hR.le] at jump
    exact (le_abs_self _).trans jump
  · intro K p n
    choose e he small using cover K (modulus p n)
    refine ⟨e,he,fun x σ => (small x σ).trans ?_⟩
    have hd : 0 < rootDiscr K := zero_lt_one.trans_le (root_ge_one K)
    rw [exp_add, exp_add, exp_nat_mul, exp_log (by exact_mod_cast p.2.pos),
      exp_log hR, exp_log hd, mul_assoc]
    change (((p:ℕ)^n:ℕ):ℝ) * _ ≤ _
    rw [Nat.cast_pow]
    gcongr

structure Sample (W : Web) where
  k : ℕ
  s : ℝ
  H : ℝ

variable {W : Web} {K : GField}

namespace Sample

variable (a : Sample W)

abbrev u := exp a.s
abbrev z := a.k/W.R^7

def Data : Prop :=
  Sky W ∧ W.L ∈ Set.Icc 1 (r W) ∧
  0 < W.c ∧ 0 < a.u ∧ W.R^128 ≤ a.k ∧
  a.H ∈ Set.Icc (W.R*a.k*a.u/4/W.c) (4*W.R*a.k*a.u/W.c) ∧
  W.δ = 1/(W.R^10000*a.H)

structure Good : Prop where
  ample : Ample W.R
  data : a.Data
  full : FullPrice (W.B W.z) W.p
  trees : Grow
  loose : Loose
  tight : Tight

abbrev width (w : ℝ) := a.k * (w + W.R⁻¹ ^ 8)

abbrev loss (J : Band K.G) (w N : ℝ) :=
  (a.k:ℝ)^2 / W.c * (w*J.cost + K.d*a.u*N) + K.d*a.k*a.H/W.R^8

variable {a}

lemma Good.temp (h : a.Good) : 0 ≤ a.H := by waterfall [h.data]
lemma Good.order (h : a.Good) : 1 ≤ a.k := by waterfall [h.data]

lemma Good.train [FineWeb W] (h : a.Good)
    (p : Plan W K) (seeds : Seeds p) (armed : p.S.Armed)
    {J} (clip : Clip p.S J a.s (1/8) p.M)
    (v : p.v ≤ W.R)
    (basic : p.D ∈ Set.Icc 1 (W.R^2))
    (extra : p.T ∈ Set.Icc 0 (A*p.v))
    (fee : p.N ∈ Set.Icc 0 ((r W)^7))
    {m} (prec : m ≤ ⌈a.k*p.rate/W.L⌉₊) :
    Train p.S J a.k a.H m (a.width p.width) (a.loss J p.width p.N) := by
  let t : Node p := ⟨a.k, J, a.s, a.H⟩
  have sqrt : (8:ℝ) ≤ t.root := Real.le_sqrt_of_sq_le (by waterfall [h.data])
  have valid : t.Valid :=
    ⟨⟨h.ample, h.data.2.1, h.data.2.2.1, armed, ⟨h.full,armed.split⟩,
      clip.one, v, basic, extra, fee⟩,
      h.data.2.2.2.2.1, clip.widen (by waterfall [sqrt]) (by waterfall [sqrt]),
      by waterfall [h.data, sqrt], by waterfall [h.data, sqrt]⟩
  have route := h.trees seeds t valid
  exact (route.back h.temp (Nat.zero_le _) prec).weaken
    (by waterfall [valid.deck]) (by waterfall [valid.deck])

end Sample

abbrev C := 10*A

structure Request (W : Web) (K : GField) extends Sample W where
  S : Desk W K
  T : Desk W Q
  J : Band K.G
  M : ℝ
  f : ℝ

namespace Request

variable (a : Request W K)

abbrev v := V K W.R a.M
abbrev rate (n : ℕ) := n * W.L / a.k
abbrev widthRate (n : ℕ) := a.rate n + A*a.v

structure OK : Prop extends a.toSample.Good where
  armed : a.S.Armed
  high : a.T.High
  covers : a.T.Covers a.S
  clip : Clip a.S a.J a.s (1/8) a.M
  cap : a.v ≤ W.R
  fixed : Fixed K a.f
  cheap : a.f ≤ a.k/W.R^8

def Atlas : Prop :=
  a.Data ∧ 1 ≤ K.d ∧
  a.v ∈ Set.Icc (r W) W.R ∧
  a.f ≤ a.k/W.R^8 ∧
  a.J.cost ∈ Set.Icc 0 (K.d * a.u)

namespace OK

variable {a} (h : a.OK)
include h

lemma atlas : a.Atlas := by
  refine ⟨h.data, K.d_pos, ⟨?_, h.cap⟩, h.cheap, a.J.cost_nonneg, h.clip.cost⟩
  rw [v,V]
  linarith only [log_nonneg h.clip.one, log_nonneg (root_ge_one K)]

lemma fixed_le : a.f + 2 ≤ a.z := by waterfall [h.atlas]

variable [FineWeb W]

lemma trunk {n} (lo : a.k ≤ n) (hi : a.rate n ≤ W.R) :
    Train a.S a.J a.k a.H n (a.width (a.widthRate n))
      (a.loss a.J (a.widthRate n) 0) := by
  let p : Plan W K := ⟨a.S, a.M, a.rate n, 0, 0⟩
  refine h.train p (h.loose p rfl) h.armed h.clip h.cap
    ⟨by waterfall [h.atlas, lo], hi.trans (by waterfall [h.atlas])⟩
    (by waterfall [h.atlas]) (by waterfall [h.atlas]) ?_
  have le : a.k*p.rate/W.L ≤ ⌈a.k*p.rate/W.L⌉₊ := Nat.le_ceil _
  exact Nat.cast_le (α := ℝ) |>.mp ((show (n:ℝ) ≤ _ by waterfall [h.atlas]).trans le)

lemma early {n} (hi : a.rate n ≤ W.R) (m : ℕ) (_ : m ≤ n) (lo : a.k ≤ m)
    (gap : a.rate m + C*a.v ≤ a.rate n) :
    Delivery a.S a.J a.H a.k n m
      ((a.rate m + C*a.v)*a.J.cost + K.d*a.u/W.R^2) := by
  have sep : (a.rate m + C*a.v)*a.k/W.L ≤ n := by
    apply (div_le_iff₀ W.L_pos).mpr
    exact (le_div_iff₀ (by waterfall [h.atlas])).mp gap
  have cap : a.rate m ≤ W.R := le_trans (by waterfall [h.atlas, lo, sep]) hi
  exact (h.trunk lo cap).deliver h.armed.toReady h.temp h.fixed h.fixed_le le_rfl
    (.inl ⟨rfl,rfl⟩)
    (by waterfall [h.atlas, lo, sep]) (by waterfall [h.atlas, lo, sep])
    (by waterfall [h.atlas] unfold [chi])

end OK

abbrev I : Band Q.G := .Ico (a.s - 1/8) a.s

abbrev tail : Plan W Q :=
  ⟨a.T, 1, (r W)^3 + 2*A*a.v, A*V Q W.R 1, (r W)^7⟩

def b := ⌈a.k*a.tail.width/W.L⌉₊

namespace OK

variable {a} (h : a.OK)
include h

omit h in
lemma tail_clip : Clip a.T a.I a.s (1/8) 1 := by
  have := subsingleton_Q_G
  exact ⟨by norm_num, by norm_num, le_rfl, le_rfl,
    .inr ⟨1, fun _ _ _ => Subsingleton.elim ..⟩, Band.piecesLE_Ico _ _⟩

lemma chart :
    a.Atlas ∧ Q.d = 1 ∧ a.tail.v = r W ∧
    a.I.cost ∈ Set.Icc 0 (Q.d*a.u) ∧
    a.k*a.tail.width/W.L ≤ a.b :=
  ⟨h.atlas, d_Q, V_Q _, ⟨a.I.cost_nonneg, tail_clip.cost⟩, Nat.le_ceil _⟩

lemma short : a.I.span ≤ W.L := by
  have lt : a.s - 1/8 < a.s := by linarith
  rw [I, Band.span, Band.left_Ico lt, Band.right_Ico lt]
  waterfall [h.atlas]

variable [FineWeb W]

lemma tail_train :
    Train a.T a.I a.k a.H a.b (a.width a.tail.width)
      (a.loss a.I a.tail.width a.tail.N) := by
  have seeds := h.tight a.tail h.high rfl rfl rfl (by waterfall [h.chart])
  exact h.train a.tail seeds h.high.toArmed tail_clip (by waterfall [h.chart])
    (by waterfall [h.chart]) (by waterfall [h.chart]) (by waterfall [h.chart]) le_rfl

lemma deliver {n} (lo : a.k ≤ n) (hi : a.rate n ≤ W.R) :
    Delivery a.S a.J a.H a.k n n
      (a.rate n * a.J.cost + C*K.d*a.u*(a.v + (r W)^8)) := by
  have kb : a.k ≤ a.b := by waterfall [h.chart]
  let w := ((n:ℝ)-a.k+a.b)*W.L + a.z - 3
  have joint := (h.trunk lo hi).splice h.armed.toReady h.high.toReady h.covers h.fixed.basis
    h.tail_train h.short h.clip.sub h.order h.temp lo kb (w'' := w)
    (by waterfall [h.chart]) (by waterfall [h.chart])
  have len : ((n-a.k:ℕ):ℝ) = (n:ℝ)-a.k := Nat.cast_sub lo
  exact joint.deliver h.armed.toReady h.temp h.fixed h.fixed_le le_rfl
    (.inr ⟨rfl, rfl, by omega⟩)
    (by waterfall [h.chart, lo, len]) (by waterfall [h.chart, lo, len])
    (by waterfall [h.chart] unfold [chi])

end OK
end Request

public theorem production (farm : Farm.API) (peak : Peak.API) : Production := by
  refine ⟨C, by waterfall [], ?_⟩
  filter_upwards [ample, eventually_gt_atTop 0] with R amp pos
  intro K
  obtain ⟨f,fix⟩ := fixed K
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R^128)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f*R^8))] with k order cheap
  intro W _ S T J s M H n u v B arm high cov full eq c dens prime sub pieces allow one cap lo hi lower upper
  subst R
  have per : W.L ∈ Set.Icc 1 (r W) := by
    constructor
    · have l4 : 1 ≤ log (2 ^ 2) := by
        rw [Real.log_pow]
        waterfall [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
      exact l4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast show 2^2 ≤ (W.p:ℕ) by omega))
    · apply Real.log_le_log (by exact_mod_cast W.p.2.pos)
      rw [← arm.zoomPrime]
      exact arm.small _
  let a : Request W K := ⟨⟨k,s,H⟩, S,T,J,M,f⟩
  have dat : a.Data :=
    ⟨amp.sky, per, c, exp_pos _, order,
      ⟨(div_le_iff₀ c).mpr lower, (le_div_iff₀ c).mpr upper⟩,
      dens.trans (one_div _).symm⟩
  have ok : a.OK :=
    ⟨⟨amp,dat,full,grow farm,loose farm,tight farm peak⟩,
      arm, high, cov, ⟨by norm_num, by norm_num, one, sub, allow, pieces⟩,
      cap, fix, (le_div_iff₀ (pow_pos pos _)).mpr cheap⟩
  exact ⟨ok.deliver lo hi, ok.early hi⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree
