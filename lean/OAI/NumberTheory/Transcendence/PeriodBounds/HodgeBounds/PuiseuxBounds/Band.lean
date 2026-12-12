module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteIntegrals.Series

/-!
# Functions on closed annuli

The Banach algebra, in terms of the two boundary circles (identified
by Laurent coefficients). Max of the circle Gauss norms.
Actual bilateral series, with both radius-convergence conditions.

Builds particularly on OAI.NumberTheory.Transcendence.PeriodRelations.FiniteIntegrals.Series; the ingredients
here include adaptations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open OAI.NumberTheory.Transcendence.PeriodRelations.FiniteIntegrals Filter Topology

/-- A closed annulus, given by the data of scales for the two margins.
Different choices of units realizing the same radii needn't be
identified. Restrictions include those identity inclusions, i.e.
the preorder takes care of the redundancy. -/
structure Band (K : Type) [NontriviallyNormedField K] where
  scale : Bool → K
  ne (b) : scale b ≠ 0
  width : ‖scale false‖ < ‖scale true‖

namespace Band

variable {K : Type} [NontriviallyNormedField K]
variable (U V : Band K)

def rad (b : Bool) : ℝ := ‖U.scale b‖
abbrev lo := U.rad false
abbrev hi := U.rad true

lemma pos (b) : 0 < U.rad b := norm_pos_iff.mpr (U.ne b)

lemma lt : U.lo < U.hi := U.width

lemma lo_le (b) : U.lo ≤ U.rad b := by
  cases b
  exact le_rfl
  exact U.lt.le

lemma le_hi (b) : U.rad b ≤ U.hi := by
  cases b
  exact U.lt.le
  exact le_rfl

instance : Preorder (Band K) where
  le U V := V.lo ≤ U.lo ∧ U.hi ≤ V.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩

def Fits (r : ℝ) := U.lo ≤ r ∧ r ≤ U.hi

lemma fits_rad (b) : U.Fits (U.rad b) := ⟨U.lo_le b, U.le_hi b⟩

lemma Fits.mono {U V : Band K} {r : ℝ} (h : U.Fits r) (le : U ≤ V) : V.Fits r :=
  ⟨le.1.trans h.1, h.2.trans le.2⟩

def pick (n : ℤ) : Bool := decide (0 ≤ n)

lemma negPow {n : ℤ} (hn : n ≤ 0) {a b : ℝ} (h : 0 < a) (le : a ≤ b) :
    b ^ n ≤ a ^ n := by
  rw [← neg_neg n, zpow_neg, zpow_neg a]
  exact inv_anti₀ (by positivity)
    (zpow_le_zpow_left₀ (neg_nonneg.mpr hn) h.le le)

lemma Fits.pow_le {U : Band K} {r : ℝ} (h : U.Fits r) (n : ℤ) :
    r ^ n ≤ U.rad (pick n) ^ n := by
  by_cases hn : 0 ≤ n
  · simpa [pick, hn] using zpow_le_zpow_left₀ hn ((U.pos _).trans_le h.1).le h.2
  simpa [pick, hn] using negPow (not_le.mp hn).le (U.pos _) h.1

/-- Both limits. -/
def Decays (c : ℤ → K) :=
  ∀ b, Tendsto (fun n => c n * U.scale b ^ n) cofinite (𝓝 0)

lemma Decays.at_point {U : Band K} {c : ℤ → K} (h : U.Decays c)
    {x : K} (hx : U.Fits ‖x‖) :
    Tendsto (fun n => c n * x ^ n) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [dist_zero_right, norm_mul, norm_zpow]
  filter_upwards [eventually_all.mpr (fun b => Metric.tendsto_nhds.mp (h b) ε hε)]
    with n hn
  exact (mul_le_mul_of_nonneg_left (hx.pow_le n) (norm_nonneg _)).trans_lt
    (by simpa [rad] using hn (pick n))

/-- Convert circle coefficient to Laurent coefficient. -/
def read (b : Bool) (f : Series ℤ K) (n : ℤ) : K :=
  f.coeff n / U.scale b ^ n

lemma read_add (b : Bool) (f g : Series ℤ K) : U.read b (f + g) = U.read b f + U.read b g :=
  funext fun _ => add_div _ _ _

variable [IsUltrametricDist K] [CompleteSpace K]

lemma read_C (b) (x : K) (n) :
    U.read b (algebraMap K _ x) n = if 0 = n then x else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, read, ← Series.mon_zero,
    Series.coeff_smul, Series.coeff_mon]
  split
  · subst n; simp
  simp

lemma read_mul (b) (f g : Series ℤ K) (n) :
    HasSum (fun i : ℤ × ℤ => if i.1 + i.2 = n then
      U.read b f i.1 * U.read b g i.2 else 0) (U.read b (f * g) n) := by
  convert! (Series.convolution f g n).div_const (U.scale b ^ n) using 1
  ext i
  split
  · subst n; rw [read, read, zpow_add₀ (U.ne _), div_mul_div_comm]
  rw [zero_div]

def both : Subalgebra K (Bool → Series ℤ K) where
  carrier := {f | ∀ b, U.read b (f b) = U.read false (f false)}
  add_mem' {f g} hf hg b := by
    simp only [Pi.add_apply, read_add, hf b, hg b]
  mul_mem' {f g} hf hg b := funext fun n => by
    simp only [Pi.mul_apply, ← (U.read_mul _ _ _ n).tsum_eq, hf b, hg b]
  algebraMap_mem' x b := funext fun n =>
    (U.read_C _ x n).trans (U.read_C _ x n).symm

/-- Annulus algebra. -/
def A : Type := U.both

instance : NormedCommRing U.A := inferInstanceAs (NormedCommRing U.both)
instance : NormedAlgebra K U.A := inferInstanceAs (NormedAlgebra K U.both)
instance : NormOneClass U.A := ⟨norm_one (α := Bool → Series ℤ K)⟩
instance : Nontrivial U.A := inferInstanceAs (Nontrivial U.both)

instance : CompleteSpace U.A := by
  have h : IsClosed (U.both : Set (Bool → Series ℤ K)) := by
    change IsClosed {f : Bool → Series ℤ K | ∀ b, U.read b (f b) = U.read false (f false)}
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun b => isClosed_eq ?_ ?_ <;>
      refine continuous_pi fun n => ?_ <;> unfold read <;> fun_prop
  exact h.completeSpace_coe

def rim (b : Bool) : U.A →ₐ[K] Series ℤ K :=
  (Pi.evalAlgHom K _ b).comp U.both.val

def coeff (f : U.A) : ℤ → K :=
  U.read false (U.rim false f)

lemma read_eq (f : U.A) (b) : U.read b (U.rim b f) = U.coeff f :=
  (show U.both from f).property b

lemma rim_coeff (f : U.A) (b) (n) :
    (U.rim b f).coeff n = U.coeff f n * U.scale b ^ n := by
  rw [← U.read_eq f b, read, div_mul_cancel₀ _ (zpow_ne_zero _ (U.ne _))]

lemma decays (f : U.A) : U.Decays (U.coeff f) := by
  intro b
  simp_rw [← rim_coeff]
  exact (U.rim b f).tendsto

lemma ext {f g : U.A} (h : ∀ n, U.coeff f n = U.coeff g n) : f = g :=
  Subtype.ext (funext fun b => show U.rim b f = U.rim b g by
    ext; rw [rim_coeff, rim_coeff, h])

lemma rim_injective (b) : Function.Injective (U.rim b) :=
  fun _ _ h => U.ext fun _ => by rw [← U.read_eq _ b, ← U.read_eq _ b, h]

instance : IsDomain U.A := Function.Injective.isDomain (U.rim false) (U.rim_injective false)

lemma rim_le (f : U.A) (b) : ‖U.rim b f‖ ≤ ‖f‖ :=
  norm_le_pi_norm ((show U.both from f).val) b

lemma norm_le {f : U.A} {c : ℝ} (hc : 0 ≤ c) : ‖f‖ ≤ c ↔ ∀ b, ‖U.rim b f‖ ≤ c :=
  pi_norm_le_iff_of_nonneg (x := (show U.both from f).val) hc

lemma norm_lt {f : U.A} {c : ℝ} (hc : 0 < c) :
    ‖f‖ < c ↔ ∀ b n, ‖U.coeff f n‖ * U.rad b ^ n < c := by
  have h : ‖f‖ < c ↔ ∀ b, ‖U.rim b f‖ < c :=
    pi_norm_lt_iff (x := (show U.both from f).val) hc
  simp_rw [h, Series.norm_lt hc, rim_coeff, norm_mul, norm_zpow, rad]

instance : IsUltrametricDist U.A := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro f g
  rw [U.norm_le (by positivity)]
  intro b
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (U.rim_le ..) (U.rim_le ..))

lemma surj_coeff {c : ℤ → K} (h : U.Decays c) : ∃ f, U.coeff f = c := by
  let g (b) : Series ℤ K := ⟨_, h b⟩
  have eq (b) : U.read b (g b) = c :=
    funext fun _ => mul_div_cancel_right₀ _ (zpow_ne_zero _ (U.ne _))
  exact ⟨(⟨g, fun b => (eq b).trans (eq false).symm⟩ : U.both), eq false⟩

@[simp] lemma coeff_add (f g : U.A) (n) :
    U.coeff (f + g) n = U.coeff f n + U.coeff g n := add_div _ _ _

@[simp] lemma coeff_sub (f g : U.A) (n) :
    U.coeff (f - g) n = U.coeff f n - U.coeff g n := sub_div _ _ _

@[simp] lemma coeff_smul (c : K) (f : U.A) (n) :
    U.coeff (c • f) n = c * U.coeff f n := (mul_div_assoc _ _ _)

@[simp] lemma coeff_zero (n) : U.coeff 0 n = 0 := zero_div _

@[simp] lemma coeff_C (x : K) (n) :
    U.coeff (algebraMap K _ x) n = if 0 = n then x else 0 := U.read_C false x n

@[simp] lemma coeff_one (n) :
    U.coeff 1 n = if 0 = n then 1 else 0 := by simpa using U.coeff_C 1 n

lemma coeff_mul (f g : U.A) (n : ℤ) :
    HasSum (fun i : ℤ × ℤ => if i.1 + i.2 = n then
      U.coeff f i.1 * U.coeff g i.2 else 0) (U.coeff (f * g) n) :=
  U.read_mul false (U.rim false f) (U.rim false g) n

variable {U V}

lemma exists_restriction (h : V ≤ U) :
    ∃ s : U.A →ₐ[K] V.A, ∀ f, V.coeff (s f) = U.coeff f := by
  have hf (f : U.A) : V.Decays (U.coeff f) :=
    fun b => (U.decays f).at_point ((V.fits_rad b).mono h)
  choose s hs using fun f => V.surj_coeff (hf f)
  exact ⟨{
    toFun := s
    map_add' := fun _ _ => V.ext fun _ => by rw [hs, coeff_add, coeff_add, hs, hs]
    map_zero' := V.ext fun _ => by rw [hs, coeff_zero, coeff_zero]
    map_one' := V.ext fun _ => by rw [hs, coeff_one, coeff_one]
    map_mul' := fun _ _ => V.ext fun _ => by
      rw [hs, ← (coeff_mul ..).tsum_eq, ← (V.coeff_mul ..).tsum_eq]
      simp_rw [hs]
    commutes' := fun _ => V.ext fun _ => by rw [hs, coeff_C, coeff_C]
  }, hs⟩

def clip (h : V ≤ U) : U.A →ₐ[K] V.A := (exists_restriction h).choose

@[simp] lemma coeff_clip (h : V ≤ U) (f) (n) :
    V.coeff (clip h f) n = U.coeff f n := congrFun ((exists_restriction h).choose_spec f) n

lemma clip_injective (h : V ≤ U) : Function.Injective (clip h) :=
  fun _ _ eq => U.ext fun _ => by rw [← coeff_clip h, eq, coeff_clip]

@[simp] lemma clip_self (f : U.A) : clip le_rfl f = f :=
  U.ext (coeff_clip le_rfl f)

@[simp] lemma clip_clip {W : Band K} (h : W ≤ V) (h' : V ≤ U) (f) :
    clip h (clip h' f) = clip (h.trans h') f :=
  W.ext fun _ => by simp

variable (U)

lemma exists_mon (n : ℤ) : ∃ f, U.coeff f = fun i => if n = i then 1 else 0 :=
  U.surj_coeff fun _ => tendsto_const_nhds.congr' (by
    filter_upwards [eventually_cofinite_ne n] with i hi; simp [Ne.symm hi])

def mon (n : ℤ) : U.A := (U.exists_mon n).choose

@[simp] lemma coeff_mon (n i) : U.coeff (U.mon n) i = if n = i then 1 else 0 :=
  congrFun (U.exists_mon n).choose_spec i

lemma rim_mon (b n) : U.rim b (U.mon n) = U.scale b ^ n • Series.mon n := by
  ext i; by_cases h : n = i <;> simp [rim_coeff, Series.coeff_smul, h]

lemma rim_norm_mon (b n) : ‖U.rim b (U.mon n)‖ = U.rad b ^ n := by
  simp [rim_mon, norm_smul, rad]

lemma norm_mon (n) : ‖U.mon n‖ = U.rad (pick n) ^ n := by
  apply le_antisymm
  · rw [U.norm_le (zpow_pos (U.pos _) n).le]
    intro b
    rw [rim_norm_mon]
    exact (U.fits_rad b).pow_le n
  rw [← rim_norm_mon]
  exact U.rim_le ..

@[simp] lemma mon_zero : U.mon 0 = 1 := U.ext fun _ => by simp

lemma mon_add (m n) : U.mon (m + n) = U.mon m * U.mon n := by
  apply U.rim_injective false
  rw [map_mul, rim_mon, rim_mon, rim_mon, smul_mul_smul_comm, Series.mon_mul_mon,
    zpow_add₀ (U.ne _)]

def monU : Multiplicative ℤ →* U.Aˣ :=
  MonoidHom.toHomUnits {
    toFun := fun i => U.mon i.toAdd
    map_one' := U.mon_zero
    map_mul' := fun _ _ => U.mon_add _ _
  }

/-- Coordinate. -/
def X : U.Aˣ := U.monU (Multiplicative.ofAdd 1)

lemma X_pow (n : ℤ) : ↑(U.X ^ n) = U.mon n := by
  rw [X, ← map_zpow]
  change U.mon (n • (1 : ℤ)) = _
  simp

lemma mon_pow (i) (n : ℕ) : U.mon i ^ n = U.mon (i * n) := by
  simp only [← U.X_pow, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

@[simp] lemma clip_mon (h : V ≤ U) (n) : clip h (U.mon n) = V.mon n :=
  V.ext fun _ => by simp

@[simp] lemma clip_X (h : V ≤ U) : clip h U.X = V.X := clip_mon U h 1

lemma hasSum (f : U.A) : HasSum (fun n => U.coeff f n • U.mon n) f := by
  have h : IsInducing U.both.val := IsInducing.subtypeVal
  apply (h.hasSum_iff _ _).mp
  rw [Pi.hasSum]
  intro b
  change HasSum (fun n => U.rim b (U.coeff f n • U.mon n)) (U.rim b f)
  simp_rw [map_smul, rim_mon, smul_smul, ← rim_coeff]
  exact Series.hasSum _

/-- Summary for the annulus ring convention: coefficient bijection
and operations, in particular restriction literally preserves
Laurent coefficients. -/
theorem convention :
    Function.Injective U.coeff ∧
    (∀ c : ℤ → K, c ∈ Set.range U.coeff ↔ U.Decays c) ∧
    (∀ f g n, U.coeff (f + g) n = U.coeff f n + U.coeff g n) ∧
    (∀ (c : K) n, U.coeff (algebraMap K _ c) n = if 0 = n then c else 0) ∧
    (∀ f g (n : ℤ), HasSum (fun i : ℤ × ℤ => if i.1 + i.2 = n then
      U.coeff f i.1 * U.coeff g i.2 else 0) (U.coeff (f * g) n)) ∧
    (∀ {V} (h : V ≤ U) f n, V.coeff (clip h f) n = U.coeff f n) ∧
    (∀ n, U.coeff U.X n = if 1 = n then 1 else 0) :=
  ⟨fun _ _ h => U.ext (congrFun h),
   fun _ => ⟨by rintro ⟨f, rfl⟩; exact U.decays f, U.surj_coeff⟩,
   U.coeff_add, U.coeff_C, U.coeff_mul,
   fun h => coeff_clip h,
   U.coeff_mon 1⟩

end Band

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
