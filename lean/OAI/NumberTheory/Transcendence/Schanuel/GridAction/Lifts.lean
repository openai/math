module

public import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Boundary
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates

/-!
# Lifts of dyadic grid points

Rescaling integer coordinates by powers of two converts convergence on the
grid into convergence of complex displacements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Filter Topology

/-- Vector of integer pixel coordinates. -/
abbrev GridPoint (ι : Type) := ι ⊕ ι → ℤ

variable {ι : Type} {b : ℕ}

/-- ThermalReg to bus labels. -/
def post (b : ℕ) : GridPoint ι →+ ComplexDigits b ι where
  toFun z := (ComplexDigits.bits b ι).symm (fun i => (z i : Bits b))
  map_zero' := by ext i <;> simp [ComplexDigits.bits_symm_apply]
  map_add' z z' := by rw [← map_add]; simp; rfl

lemma post_bits (z : GridPoint ι) :
    ComplexDigits.bits b ι (post b z) = fun i => (z i : Bits b) :=
  AddEquiv.apply_symm_apply _ _

/-- Unsigned representative. -/
def raw (x : ComplexDigits b ι) : GridPoint ι := fun i => (ComplexDigits.bits b ι x i).val

lemma post_raw (x : ComplexDigits b ι) : post b (raw x) = x := by
  apply (ComplexDigits.bits b ι).injective
  rw [post_bits]
  funext i
  simp [raw]

/-- Physical value with mesh 2⁻ⁿ. -/
def phys (n : ℕ) : GridPoint ι →+ (ι → ℂ) where
  toFun z := (ComplexDigits.parts ι).symm (fun i => z i / (2 : ℝ) ^ n)
  map_zero' := by
    rw [← map_zero (ComplexDigits.parts ι).symm]
    simp; rfl
  map_add' z z' := by rw [← map_add]; simp [add_div]; rfl

lemma phys_coord (n) (z : GridPoint ι) (i) :
    ComplexDigits.parts ι (phys n z) i = z i / (2 : ℝ) ^ n :=
  congrFun ((ComplexDigits.parts ι).apply_symm_apply _) i

/-- Physical value with mesh 2⁻ⁿ. -/
def loc (n : ℕ) (x : ComplexDigits b ι) : ι → ℂ :=
  phys n (raw x)

lemma loc_value (n) (x : ComplexDigits b ι) :
    loc n x = (2 ^ n : ℝ)⁻¹ • ComplexDigits.value x := by
  apply (ComplexDigits.parts ι).injective
  rw [map_smul, ComplexDigits.parts_value]
  funext i
  rw [loc, phys_coord, Pi.smul_apply, smul_eq_mul]
  simp [raw, Chip.value, div_eq_inv_mul]

lemma continuous_parts : Continuous (ComplexDigits.parts ι) := by
  refine continuous_pi fun i => ?_
  cases i <;> simp <;> fun_prop

lemma continuous_parts_symm : Continuous (ComplexDigits.parts ι).symm := by
  refine continuous_pi fun i => ?_
  simp [ComplexDigits.parts_symm]
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

lemma tendsto_via_parts {x : ℕ → ι → ℂ} {v : ι → ℂ} :
    Tendsto x gridFilter (𝓝 v) ↔ ∀ i,
      Tendsto (fun n => ComplexDigits.parts ι (x n) i) gridFilter (𝓝 (ComplexDigits.parts ι v i)) := by
  refine ⟨fun h => tendsto_pi_nhds.mp ((continuous_parts.tendsto _).comp h), fun h => ?_⟩
  simpa [Function.comp_def] using
    (continuous_parts_symm.tendsto _).comp
      (tendsto_pi_nhds.mpr h)

lemma tendsto_phys {z : ℕ → GridPoint ι} {v : ι → ℂ} :
    Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) ↔ ∀ i,
      Tendsto (fun n => z n i / (2 : ℝ)^n) gridFilter (𝓝 (ComplexDigits.parts ι v i)) := by
  simp only [tendsto_via_parts, phys_coord]

def Fits (r : ℕ) (z : GridPoint ι) : Prop :=
  ∀ i, |z i| ≤ r

lemma fits_raw (x : ComplexDigits b ι) : Fits (2^b) (raw x) := by
  intro i
  rw [raw, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

lemma fits_sub_raw (x y : ComplexDigits b ι) : Fits (2^b) (raw x - raw y) := by
  intro i
  rw [Pi.sub_apply, abs_le]
  unfold raw
  have := ZMod.val_lt (ComplexDigits.bits b ι x i)
  have := ZMod.val_lt (ComplexDigits.bits b ι y i)
  omega

lemma fits_div {n k : ℕ} {z : GridPoint ι} :
    Fits (2 ^ (n + k)) z ↔ ∀ i, |z i / (2 : ℝ)^n| ≤ 2^k := by
  apply forall_congr'
  intro i
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2^n by positivity),
    div_le_iff₀ (by positivity), mul_comm, ← pow_add]
  norm_cast

lemma fits_div_sub {n k : ℕ} {z : GridPoint ι} (hk : k ≤ n) :
    Fits (2 ^ (n - k)) z ↔ ∀ i, |z i / (2 : ℝ)^n| ≤ (2^k)⁻¹ := by
  apply forall_congr'
  intro i
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2^n by positivity),
    div_le_iff₀ (by positivity), mul_comm, ← pow_sub₀ 2 (by norm_num) hk]
  norm_cast

lemma fits_of_tendsto_zero [Finite ι] {z : ℕ → GridPoint ι}
    (h : Tendsto (fun n => phys n (z n)) gridFilter (𝓝 0)) (k : ℕ) :
    ∀ᶠ n in gridFilter, Fits (2 ^ (n - k)) (z n) := by
  have ge : ∀ᶠ n in gridFilter, k ≤ n := (eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop
  have small : ∀ᶠ n in gridFilter, ∀ i, |z n i / (2 : ℝ)^n| ≤ (2^k)⁻¹ := by
    refine eventually_all.mpr fun i => ?_
    have hh := (tendsto_phys.mp h i).abs
    rw [map_zero, Pi.zero_apply, abs_zero] at hh
    exact hh.eventually (ge_mem_nhds (by positivity))
  exact (ge.and small).mono fun _ e => (fits_div_sub e.1).mpr e.2

lemma fits_of_tendsto [Finite ι] {z : ℕ → GridPoint ι} {v : ι → ℂ}
    (h : Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v))
    {k : ℕ → ℕ} (hk : Tendsto k gridFilter atTop) :
    ∀ᶠ n in gridFilter, Fits (2 ^ (n + k n)) (z n) := by
  have hk' := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp hk
  simp_rw [fits_div]
  refine eventually_all.mpr fun i => ?_
  obtain ⟨c,hc⟩ := exists_gt |ComplexDigits.parts ι v i|
  exact (((tendsto_phys.mp h i).abs.eventually (ge_mem_nhds hc)).and
    (hk'.eventually (eventually_ge_atTop c))).mono fun _ e => le_trans e.1 e.2

lemma converge_of_fits {z : ℕ → GridPoint ι} {k : ℕ}
    (h : ∀ᶠ n in gridFilter, Fits (2 ^ (n + k)) (z n)) :
    ∃ v, Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) := by
  have each (i) : ∃ c, Tendsto (fun n => z n i / (2 : ℝ)^n) gridFilter (𝓝 c) := by
    obtain ⟨c, -, hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp
      (isCompact_Icc (a := -(2^k)) (b := 2^k))
      (Ultrafilter.map (fun n => z n i / (2 : ℝ)^n) (hyperfilter ℕ))
      (le_principal_iff.mpr (h.mono fun _ e => abs_le.mp (fits_div.mp e i)))
    exact ⟨c,hc⟩
  choose c hc using each
  refine ⟨(ComplexDigits.parts ι).symm c, tendsto_phys.mpr ?_⟩
  simpa using hc

lemma vanish_of_fits {z : ℕ → GridPoint ι} {k : ℕ → ℕ}
    (hk : Tendsto k gridFilter atTop) (kle : ∀ᶠ n in gridFilter, k n ≤ n)
    (h : ∀ᶠ n in gridFilter, Fits (2 ^ (n - k n)) (z n)) :
    Tendsto (fun n => phys n (z n)) gridFilter (𝓝 0) := by
  rw [tendsto_phys, map_zero]
  intro i
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    ((kle.and h).mono fun _ e => (fits_div_sub e.1).mp e.2 i)
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hk))

section Edge

variable {A : ℕ → Type} [∀ n, Alphabet (A n)]

private lemma fair_bits [Finite ι] {b : ℕ → ℕ} {f : ∀ n, A n → ComplexDigits (b n) ι}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (i) :
    ∀ᶠ n in gridFilter, Fair (fun x => ComplexDigits.bits (b n) ι (f n x) i) :=
  hf.mono fun _ hn => (Fair.eval i).comp ((Fair.equivalence (ComplexDigits.bits _ _).toEquiv).comp hn)

lemma zone_straight [Finite ι] {b r : ℕ → ℕ} (h : SmallBoundary b r)
    {f : ∀ n, A n → ComplexDigits (b n) ι} (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z, Fits (r n) z →
      post (b n) z = f n (x.1 n) - f n (x.2 n) →
      raw (f n (x.1 n)) - raw (f n (x.2 n)) = z := by
  filter_upwards [eventually_all.mpr (fun i => h.straight (fair_bits hf i))] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn z hz e
  funext i
  apply hn i _ (hz i)
  rw [← Pi.sub_apply, ← map_sub, ← e, post_bits]

lemma zone_wrap [Finite ι] {b r : ℕ → ℕ} (h : SmallBoundary b r)
    {f g : ∀ n, A n → ComplexDigits (b n) ι}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (hg : ∀ᶠ n in gridFilter, Fair (g n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z z',
      Fits (r n) z → Fits (r n) z' →
      post (b n) z = f n (x.1 n) - g n (x.1 n) →
      post (b n) z' = f n (x.2 n) - g n (x.2 n) →
      raw (f n (x.1 n)) - raw (g n (x.1 n)) - z =
        raw (f n (x.2 n)) - raw (g n (x.2 n)) - z' := by
  filter_upwards [eventually_all.mpr
    (fun i => h.wrap_eq (fair_bits hf i) (fair_bits hg i))] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn z z' hz hz' e e'
  funext i
  apply hn i _ _ (hz i) (hz' i)
  · rw [← Pi.sub_apply, ← map_sub, ← e, post_bits]
  · rw [← Pi.sub_apply, ← map_sub, ← e', post_bits]

lemma straight [Finite ι] {b : ℕ → ℕ} (h : Tendsto (fun n => b n - n) gridFilter atTop)
    {f : ∀ n, A n → ComplexDigits (b n) ι} (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ (z : ℕ → GridPoint ι) v,
      Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) →
      (∀ᶠ n in gridFilter, post (b n) (z n) = f n (x.1 n) - f n (x.2 n)) →
      ∀ᶠ n in gridFilter, raw (f n (x.1 n)) - raw (f n (x.2 n)) = z n := by
  let t n := (b n - n) / 2
  have ht : Tendsto t gridFilter atTop := tendsto_atTop.2 fun k =>
    (tendsto_atTop.1 h (2*k)).mono fun n hn => by dsimp [t]; omega
  have hgap : Tendsto (fun n => b n - (n + t n)) gridFilter atTop :=
    tendsto_atTop_mono (fun n => by dsimp [t]; omega) ht
  filter_upwards [zone_straight (SmallBoundary.pow hgap) hf] with x hx z v hz e
  filter_upwards [hx, fits_of_tendsto hz ht, e] with n hn hr hp
  exact hn _ hr hp

end Edge

def chop (x : ι → ℂ) : GridPoint ι :=
  fun i => ⌊ComplexDigits.parts ι x i⌋

lemma post_chop (x : ι → ℂ) : post b (chop x) = ComplexDigits.rd b x := by
  apply (ComplexDigits.bits b ι).injective
  rw [post_bits, ComplexDigits.bits_rd]
  rfl

lemma chop_limit (x : ℕ → ι → ℂ) :
    Tendsto (fun n => (2 ^ n : ℝ)⁻¹ • x n - phys n (chop (x n))) gridFilter (𝓝 0) := by
  rw [tendsto_via_parts, map_zero]
  intro i
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    phys_coord, chop, Pi.zero_apply, ← div_eq_inv_mul, ← sub_div]
  have van : Tendsto (fun n => 1 / (2 : ℝ)^n) gridFilter (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).mono_left Nat.hyperfilter_le_atTop
  refine squeeze_zero
    (fun _ => div_nonneg (sub_nonneg.mpr (Int.floor_le _)) (by positivity))
    (fun _ => div_le_div_of_nonneg_right ?_ (by positivity)) van
  exact (Int.fract_lt_one _).le

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
