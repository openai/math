module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Upper

/-!
# Picking a coefficient

For a hub height with tide close to target, choose an arbitrarily
large power and a maximizing coefficient with good value *after* a
height increase. Thus small margin to pay, while controlling the
effective depth of the exponent.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

def push (d : Level) (A : ℝ) := A * (d.R / d.k)

def bit (_ : TensorSeries M X i d S s C) (A : ℝ) := C * (A / d.k)
def delta (_ : TensorSeries M X i d S s C) := s.delta d.lam C S
def spend (A : ℝ) := C * (A * (1 / d.k + T.delta))

variable {A : ℝ}

theorem push_pos (ha : 0 < A) : 0 < push d A :=
  mul_pos ha (div_pos d.R_pos d.k_pos)

theorem bit_pos (ha : 0 < A) : 0 < T.bit A :=
  mul_pos T.pos (div_pos ha d.k_pos)

theorem delta_nonneg : 0 ≤ T.delta :=
  s.delta_nonneg d.lam_pos.le T.pos.le T.shallow

theorem spend_eq : T.spend A = T.bit A + C*A*T.delta := by
  unfold spend bit; ring

theorem bit_le (ha : 0 < A) : T.bit A ≤ T.spend A := by
  rw [T.spend_eq]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg T.pos.le ha.le) T.delta_nonneg)

theorem spend_pos (ha : 0 < A) : 0 < T.spend A :=
  (T.bit_pos ha).trans_le (T.bit_le ha)

structure High (B : ConicProfile F) (A h : ℝ) : Prop where
  le : d.R ≤ h
  tight : T.tide B h ≤ T.target B + T.bit A

/-- At base hub: good value. Little value loss for hub increased.
And exponent of controlled depth. -/
structure Pearl (B : ConicProfile F) (A h : ℝ) (l : ℕ) (a : J → ℤ) : Prop where
  length : 0 < l
  ne : vec (T.crest l a) ≠ 0
  value : T.target B ≤ T.value B h l a + T.bit A
  drop : T.value B h l a ≤ T.value B (h + 2 * push d A) l a + 3 * T.bit A
  depth : d.lam * depth e S (a + l • s.m) ≤ 4*C*l

section
variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
variable {V : Set RPlace} {r : Roof F V}

theorem eventually_high (r : Roof F V) (ha : 0 < A) :
    ∀ᶠ h in atTop, T.High r.bench A h :=
  ((eventually_ge_atTop _).and
    ((T.tide_limit r).eventually_le_const (lt_add_of_pos_right _ (T.bit_pos ha)))).mono
    fun _ hh => ⟨hh.1,hh.2⟩

theorem pearl {h} (high : T.High r.bench A h) (ha : 0 < A) (n : ℕ) :
    ∃ l ≥ n, ∃ a, T.Pearl r.bench A h l a := by
  let j := h + 2 * push d A
  have hj : h ≤ j :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (push_pos ha).le)
  have hj' := high.le.trans hj
  obtain ⟨L,hp,hl⟩ := T.peak_seq r hj'
  have upper : ∀ᶠ l in atTop, T.peak r.bench h l < T.tide r.bench h + T.bit A :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (T.bit_pos ha)) (T.peak_ab r high.le)
  obtain ⟨m,lo,bottom,up,hn⟩ := ((hp.eventually_const_le
    (sub_lt_self _ (T.bit_pos ha))).and (hl.eventually
      ((T.peak_low r hj').and (upper.and (eventually_gt_atTop n))))).exists
  have hlen : 0 < L m := Nat.zero_le _ |>.trans_lt hn
  obtain ⟨a,hne,hv⟩ := (T.maximum r.bench hj' hlen).1
  have low : T.target r.bench ≤ T.value r.bench j (L m) a + T.bit A :=
    (T.target_le r hj').trans (sub_le_iff_le_add.mp (lo.trans hv.ge))
  refine ⟨L m,hn.le,a,hlen,hne,
    low.trans (add_le_add (T.value_anti _ hne hj) le_rfl), ?_, ?_⟩
  · refine (T.peak_ge _ high.le hlen hne).trans (up.le.trans ?_)
    change _ ≤ T.value _ j _ _ + _
    linarith only [low, high.tight]
  · linear_combination T.value_upper _ hj' hlen hne +
      (L m : ℝ) * (bottom.trans hv.ge)

end

variable {h : ℝ} {l : ℕ} {a : J → ℤ} {B : ConicProfile F}

section

variable {q : ℝ} {Z : J → ℝ}

include T in
theorem pit_over (hq : 0 ≤ q) (hz : Z ≤ q • S) :
    d.lam * s.pit Z ≤ C * q := by
  have mm : d.lam * depth e S s.m ≤ C := T.pit
  refine (mul_le_mul_of_nonneg_left (depth_mono_left e hz s.m_nonneg) d.lam_pos.le).trans ?_
  rw [depth_smul]
  linear_combination q * mm

theorem depth_over (p : T.Pearl B A h l a) (hq : 0 ≤ q) (hz : Z ≤ q • S) :
    d.lam * depth e Z (a+l • s.m) ≤ (4*C*q)*l := by
  refine (mul_le_mul_of_nonneg_left (depth_mono_left e hz (T.crest_pole B p.ne)) d.lam_pos.le).trans ?_
  rw [depth_smul]
  linear_combination q * p.depth

end

structure Slosh (S : J → ℝ) (A : ℝ) (W : J → ℝ) (q : ℝ) : Prop where
  nonneg : 0 ≤ q
  bound (j) : |A * W j - S j| ≤ q * S j

include T in
theorem pit_slosh (ha : 0 < A) {W : J → ℝ} {q} (w : Slosh S A W q) :
    (A*d.lam) * s.pit (W - matched S A) ≤ C*q := by
  have hz : A • (W - matched S A) ≤ q • S := by
    rw [smul_sub, matched_mul ha]
    exact fun j => (abs_le.mp (w.bound j)).2
  have h0 := T.pit_over w.nonneg hz
  rw [GrowthBudget.pit,depth_smul] at h0
  unfold GrowthBudget.pit; linear_combination h0

theorem depth_slosh (p : T.Pearl B A h l a) {W : J → ℝ} {q}
    (w : Slosh S A W q) :
    (A*d.lam) * depth e W a ≤ d.lam * depth e S a + (5*C*q)*l := by
  have up : A • W - S ≤ q • S := fun j => (abs_le.mp (w.bound j)).2
  have dn : S - A • W ≤ q • S := fun j =>
    (abs_sub_comm _ _).trans_le (w.bound j) |>.trans' (le_abs_self _)
  have h1 := T.depth_over p w.nonneg up
  have h2 := T.pit_over w.nonneg dn
  rw [GrowthBudget.pit,depth_sub_left] at h2
  rw [depth_sub_left,depth_add_right,depth_nsmul,depth_add_right,depth_nsmul,depth_smul] at h1
  linear_combination h1 + (l:ℝ)*h2

theorem cap_tax (ha : 0 < A) (p : T.Pearl B A h l a)
    (v) (σ : F →+* completedAt v) :
    (A*d.lam) * T.cap l a v σ ≤
      (A*d.lam)*(infinity v / 2) * breadth (Fin l → X) +
      (5*C*A*T.tax v σ)*l := by
  unfold cap
  linear_combination
    (l:ℝ) * T.offset_tax (σ := σ) ha +
    A * T.depth_over p T.tax_nonneg (show s.h v (σ.comp i) ≤ T.tax v σ • S from T.slope_tax)

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
