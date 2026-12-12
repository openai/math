module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws
import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Matching
import OAI.Analysis.QuasiAdditivePi
import OAI.NumberTheory.Transcendence.Schanuel.Register.Windows

/-!
# Digit estimates for matrices

Discharge of DigitScale.Facts. For the block estimates:
* block of rounded map: on low input, the output before rounding divided
  by the output threshold is speck-sized; reading high output is thin.
* composition error on low input: first rounding subtracts fractional part
  (bounded), then wraps (thin by the previous analysis of size divided by
  threshold, here the full register width as threshold). Wrap is harmless.
  Error due to fractional part: before final rounding, divided by the output
  threshold, it's speck-sized.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

namespace DigitScale
namespace Check

open Register

variable {X : ι → Type} {M : DigitScale ι}

variable {A : Type}

/-- Subpower bound on absolute size, uniformly in input x. -/
def SubpowerBound (M : DigitScale ι) [Norm A] (f : ∀ i, X i → A) : Prop :=
  ∃ c : ι → ℝ, M.K.log.Sub (seqGerm M.U c) ∧ ∀ i x, ‖f i x‖ ≤ c i

namespace SubpowerBound

section

variable [SeminormedAddCommGroup A] {f g : ∀ i, X i → A}

lemma of_bound (c : ℝ) (h : ∀ i x, ‖f i x‖ ≤ c) : SubpowerBound M f :=
  ⟨fun _ => c, M.K.log.sub_const c, h⟩

lemma const (f : ι → A) (hf : M.K.log.Sub (seqGerm M.U f)) :
    SubpowerBound M (fun i (_ : X i) => f i) :=
  ⟨fun i => ‖f i‖, hf.map (‖·‖) (by simp), fun _ _ => le_rfl⟩

lemma mono {B : Type} [Norm B] {g : ∀ i, X i → B} (hf : SubpowerBound M f)
    (h : ∀ i x, ‖g i x‖ ≤ ‖f i x‖) : SubpowerBound M g :=
  let ⟨c, hc, hf⟩ := hf
  ⟨c, hc, fun i x => (h i x).trans (hf i x)⟩

lemma congr (hf : SubpowerBound M f) (h : ∀ i x, f i x = g i x) : SubpowerBound M g :=
  hf.mono fun i x => (h i x).symm ▸ le_rfl

lemma add (hf : SubpowerBound M f) (hg : SubpowerBound M g) : SubpowerBound M (fun i x => f i x + g i x) :=
  let ⟨c, hc, hf⟩ := hf
  let ⟨d, hd, hg⟩ := hg
  ⟨c+d, hc.add hd, fun i x => (norm_add_le ..).trans (add_le_add (hf i x) (hg i x))⟩

lemma sum {f : α → ∀ i, X i → A} (s : Finset α) (hf : ∀ a, SubpowerBound M (f a)) :
    SubpowerBound M (fun i x => ∑ a ∈ s, f a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_bound 0 (by simp)
  | insert a _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

end

lemma mul [SeminormedRing A] {f g : ∀ i, X i → A}
    (hf : SubpowerBound M f) (hg : SubpowerBound M g) : SubpowerBound M (fun i x => f i x * g i x) :=
  let ⟨c, hc, hf⟩ := hf
  let ⟨d, hd, hg⟩ := hg
  ⟨c*d, hc.mul hd, fun i x => (norm_mul_le ..).trans
    (mul_le_mul (hf i x) (hg i x) (norm_nonneg _) ((norm_nonneg _).trans (hf i x)))⟩

private lemma floor_le (r : ℝ) : ‖⌊r⌋‖ ≤ ‖r‖ + 1 := by
  rw [Int.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_le_abs r, Int.lt_floor_add_one r]
  · linarith [le_abs_self r, Int.floor_le r]

lemma floor {f : ∀ i, X i → ℝ} (hf : SubpowerBound M f) :
    SubpowerBound M (fun i x => ⌊f i x⌋) :=
  let ⟨c, hc, hf⟩ := hf
  ⟨fun i => c i + 1, hc.add M.K.log.sub_one,
    fun i x => (floor_le _).trans (add_le_add (hf i x) le_rfl)⟩

lemma thin {f : ∀ i, X i → ℤ} (hf : SubpowerBound M f) : M.Thin f := by
  obtain ⟨c, hc, hf⟩ := hf
  let b (i : ι) := ⌊c i⌋
  have hc' : M.K.log.Sub (seqGerm M.U (fun i => ‖c i‖ + 1)) :=
    (hc.map (‖·‖) (by simp)).add M.K.log.sub_one
  have hb : M.K.log.Sub (seqGerm M.U b) :=
    hc'.mono <| Germ.coe_le.mpr (.of_forall fun i => (floor_le (c i)).trans (le_abs_self _))
  let d (i : ι) := b i + 1 + b i
  have hd : M.K.log.Sub (seqGerm M.U d) := (hb.add M.K.log.sub_one).add hb
  refine .of_encard_bound (fun i => (d i).natAbs) (MomentPacking.sub_log_small M.K.log ?_ d hd).le ?_
  · exact .of_forall fun i => by rw [M.weight_eq]; exact inv_mul_cancel₀ (M.r_pos i).ne'
  · refine .of_forall fun i => ?_
    have e : Set.range (f i) ⊆ (Finset.Icc (-b i) (b i) : Set ℤ) := by
      rintro _ ⟨x,rfl⟩
      exact Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr (by
        simpa [Int.norm_eq_abs] using hf i x)))
    refine (Set.encard_le_encard e).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc, sub_neg_eq_add]
    exact_mod_cast show (d i).toNat ≤ (d i).natAbs by omega

variable {f : ∀ i, X i → ℂ}

lemma re (hf : SubpowerBound M f) : SubpowerBound M (fun i x => (f i x).re) :=
  hf.mono fun _ _ => Complex.abs_re_le_norm _

lemma im (hf : SubpowerBound M f) : SubpowerBound M (fun i x => (f i x).im) :=
  hf.mono fun _ _ => Complex.abs_im_le_norm _

lemma rd (hf : SubpowerBound M f) (n : ι → ℕ) : M.Thin (fun i x => Line.rd (n i) (f i x)) :=
  (hf.re.floor.thin.comp_left fun i a => (a : Bits (n i))).pair
    (hf.im.floor.thin.comp_left fun i a => (a : Bits (n i)))

end SubpowerBound

/-! ## QuasiAdditive-additivity on a single wire -/

variable (M)

lemma quasi_floor : M.QuasiAdditive (fun (_ : ι) (x : ℝ) => ⌊x⌋) := by
  apply SubpowerBound.thin
  apply SubpowerBound.of_bound 2
  rintro _ ⟨a,b⟩
  change ‖⌊a+b⌋ - (⌊a⌋ + ⌊b⌋)‖ ≤ 2
  rw [Int.norm_eq_abs, abs_le]
  push_cast
  constructor
  · linarith [Int.floor_le a, Int.floor_le b, Int.lt_floor_add_one (a+b)]
  · linarith [Int.lt_floor_add_one a, Int.lt_floor_add_one b, Int.floor_le (a+b)]

variable (n : ι → ℕ)

lemma quasi_bits_rd : M.QuasiAdditive (fun i => Bits.rd (n i)) :=
  have c : M.QuasiAdditive (fun i (x : ℤ) => (x : Bits (n i))) :=
    .of_additive fun _ => Int.cast_add
  c.comp (quasi_floor M)

lemma quasi_rd : M.QuasiAdditive (fun i => Line.rd (n i)) :=
  have r : M.QuasiAdditive (fun _ => Complex.re) := .of_additive fun _ _ _ => rfl
  have l : M.QuasiAdditive (fun _ => Complex.im) := .of_additive fun _ _ _ => rfl
  ((quasi_bits_rd M n).comp r).pair ((quasi_bits_rd M n).comp l)

open scoped ComplexConjugate

lemma rd_conj :
    M.Near (fun i z => Line.rd (n i) (conj z)) (fun i z => Line.bar _ (Line.rd (n i) z)) :=
  .pair (.refl _) ((quasi_bits_rd M n).map_neg fun _ => Complex.im)

lemma quasi_bits_frac : M.QuasiAdditive (fun i (x : Bits (n i)) => x.frac) := by
  apply Scale.Thin.of_encard_bound (fun _ => 2) (M.eval_const _).le
  refine .of_forall fun i => ?_
  have h : ({0, -1} : Set ℝ).encard ≤ ↑(2:ℕ) := by
    norm_num [Set.encard_insert_of_notMem]
  refine (Set.encard_le_encard ?_).trans h
  rintro _ ⟨⟨a,b⟩,rfl⟩
  change (a+b).frac - (a.frac + b.frac) ∈ _
  rcases Bits.frac_add a b with e|e
  · exact Or.inl (sub_eq_zero.mpr e)
  · rw [← e, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact Or.inr rfl

lemma quasi_bits_val : M.QuasiAdditive (fun i (x : Bits (n i)) => (x.val : ℝ)) :=
  have c : M.QuasiAdditive (fun i (r : ℝ) => r * 2 ^ n i) := .of_additive fun _ _ _ => add_mul ..
  (c.comp (quasi_bits_frac M n)).congr fun _ _ => div_mul_cancel₀ _ (by positivity)

private lemma quasi_mk : M.QuasiAdditive (fun _ (x : ℝ × ℝ) => Complex.mk x.1 x.2) :=
  .of_additive fun _ _ _ => rfl

lemma quasi_value : M.QuasiAdditive (fun i (x : Line (n i)) => x.value) :=
  have r : M.QuasiAdditive (fun i (x : Line (n i)) => x.1) := .of_additive fun _ _ _ => rfl
  have l : M.QuasiAdditive (fun i (x : Line (n i)) => x.2) := .of_additive fun _ _ _ => rfl
  (quasi_mk M).comp (((quasi_bits_val M n).comp r).pair ((quasi_bits_val M n).comp l))

private lemma value_bar_eq {n} (x : Line n) :
    (Line.bar _ x).value = ⟨x.1.val, (-x.2).val⟩ := rfl

private lemma bar_value_eq {n} (x : Line n) :
    conj x.value = ⟨x.1.val, -(x.2.val : ℝ)⟩ := rfl

lemma value_bar : M.Near (fun i (x : Line (n i)) => (Line.bar _ x).value)
    (fun _ x => conj x.value) := by
  simp only [value_bar_eq, bar_value_eq]
  have h := (quasi_mk M).map_near (.pair (.refl fun i (x : Line (n i)) => (x.1.val : ℝ))
    ((quasi_bits_val M n).map_neg fun _ x => x.2))
  exact h

section

variable {a s b : ℕ}

private lemma bits_cut (x : Bits a) : Bits.rd b (x.val / 2 ^ s) = Bits.cut s b x := by
  have : ⌊(x.val : ℝ) / 2 ^ s⌋ = ↑(x.val / 2 ^ s) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.natCast_ediv, Int.floor_natCast] using
      Int.floor_div_natCast (x.val : ℝ) (2 ^ s)
  rw [Bits.rd, this, Int.cast_natCast]
  rfl

private lemma bits_place (x : Bits a) : Bits.rd b (x.val * 2 ^ s) = Bits.place s b x := by
  rw [mul_comm, show (2:ℝ)^s * x.val = ↑(2^s * x.val) by push_cast; rfl,
    Bits.rd_natCast]
  rfl

private lemma rd_cut (x : Line a) : Line.rd b (x.value / 2 ^ s) = Line.cut s b x := by
  rw [show (2:ℂ)^s = ((2^s : ℝ) : ℂ) by simp]
  simp only [Line.rd, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Line.value_re, Line.value_im, bits_cut]
  rfl

private lemma rd_place (x : Line a) : Line.rd b (x.value * 2 ^ s) = Line.place s b x := by
  rw [show (2:ℂ)^s = ((2^s : ℝ) : ℂ) by simp]
  simp only [Line.rd, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Line.value_re, Line.value_im, mul_zero, sub_zero, zero_add, bits_place]
  rfl

end

lemma quasi_cut (s b : ι → ℕ) : M.QuasiAdditive (fun i (x : Line (n i)) => Line.cut (s i) (b i) x) :=
  have h : M.QuasiAdditive (fun i (z : ℂ) => z / 2 ^ s i) := .of_additive fun _ _ _ => add_div ..
  ((quasi_rd M b).comp (h.comp (quasi_value M n))).congr fun _ x => rd_cut x

lemma quasi_place (s b : ι → ℕ) :
    M.QuasiAdditive (fun i (x : Line (n i)) => Line.place (s i) (b i) x) :=
  have h : M.QuasiAdditive (fun i (z : ℂ) => z * 2 ^ s i) := .of_additive fun _ _ _ => add_mul ..
  ((quasi_rd M b).comp (h.comp (quasi_value M n))).congr fun _ x => rd_place x

/-! ## Wrap discrepancy -/

private lemma bits_wrap (a : ℕ) (r : ℝ) :
    r - (Bits.rd a r).val = Int.fract r + 2 ^ a * ⌊r / 2 ^ a⌋ := by
  rw [Int.fract, sub_add, sub_right_inj, eq_sub_iff_add_eq]
  have : ⌊r / 2 ^ a⌋ = ⌊r⌋ / 2 ^ a := by simpa using Int.floor_div_natCast r (2 ^ a)
  rw [this]
  norm_cast
  rw [Bits.rd, ZMod.val_intCast, Nat.cast_pow, Nat.cast_ofNat]
  exact Int.emod_add_mul_ediv ..

/-- Discrepancy due to flooring. -/
def fract (z : ℂ) : ℂ := ⟨Int.fract z.re, Int.fract z.im⟩

/-- Discrepancy due to taking unsigned reps modulo the register modulus. -/
def wrap (a : ℕ) (z : ℂ) : ℂ :=
  let r := z / 2 ^ a
  2 ^ a * Complex.mk ⌊r.re⌋ ⌊r.im⌋

lemma wrap_eq (a : ℕ) (z : ℂ) :
    z - (Line.rd a z).value = fract z + wrap a z := by
  rw [wrap, show (2:ℂ)^a = ((2^a : ℝ) : ℂ) by simp]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, zero_mul, sub_zero, add_zero,
      Line.rd, Line.value_re, Line.value_im, fract, bits_wrap]

lemma speck_fract (f : ∀ i, X i → ℂ) : SubpowerBound M (fun i x => fract (f i x)) := by
  apply SubpowerBound.of_bound (1 + 1)
  intro i x
  have h (r : ℝ) : |Int.fract r| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h _) (h _))

lemma thin_wrap {f : ∀ i, X i → ℂ} (hf : SubpowerBound M (fun i x => f i x / 2 ^ n i)) :
    M.Thin (fun i x => wrap (n i) (f i x)) :=
  (hf.re.floor.thin.pair hf.im.floor.thin).comp_left fun i p =>
    2 ^ n i * Complex.mk p.1 p.2

private lemma bits_low (a : ℕ) {b : ℕ} (x : Bits b) :
    |((Bits.place 0 a x).val : ℝ)| ≤ 2 ^ b := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  norm_cast
  rw [Bits.place, ZMod.val_natCast, pow_zero, one_mul]
  exact (Nat.mod_le ..).trans (ZMod.val_lt x).le

lemma speck_low (t : ι → ℕ) (f : ∀ i, X i → Line (t i)) :
    SubpowerBound M (fun i x => (Line.place 0 (n i) (f i x)).value / 2 ^ t i) := by
  apply SubpowerBound.of_bound 2
  intro i x
  rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity), two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (bits_low ..) (bits_low ..))

end Check
namespace Check

open Register

/-! ## Estimates for matrices -/

variable {X : ι → Type} {M : DigitScale ι}

variable (M) (n : ι → ℕ)

section

variable (α) [Finite α]

private lemma slice (s : α → ι → ℕ) (b : ι → ℕ) :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.slice (fun j => s j i) (b i) x) :=
  Scale.QuasiAdditive.piMap (f := fun j i => Line.cut (s j i) (b i)) fun j =>
    quasi_cut M n (s j) b

private lemma inject (s : α → ι → ℕ) (b : ι → ℕ) :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.injectAt (fun j => s j i) (b i) x) :=
  Scale.QuasiAdditive.piMap (f := fun j i => Line.place (s j i) (b i)) fun j =>
    quasi_place M n (s j) b

private lemma value : M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => x.value) :=
  Scale.QuasiAdditive.piMap (f := fun _ _ => Line.value) fun _ => quasi_value M n

private lemma rd : M.QuasiAdditive (fun i (z : α → ℂ) => ComplexDigits.rd (n i) z) :=
  Scale.QuasiAdditive.piMap (f := fun _ i => Line.rd (n i)) fun _ => quasi_rd M n

private lemma bar_value :
    M.Near (fun i (x : ComplexDigits (n i) α) => (ComplexDigits.bar _ _ x).value)
      (fun _ x => star x.value) := by
  apply Scale.Near.pi
  intro j
  exact (value_bar M n).comp_right fun i (x : ComplexDigits (n i) α) => x j

private lemma bar_rd :
    M.Near (fun i (z : α → ℂ) => ComplexDigits.rd (n i) (star z))
      (fun i z => ComplexDigits.bar _ _ (ComplexDigits.rd (n i) z)) := by
  apply Scale.Near.pi
  intro j
  exact (rd_conj M n).comp_right fun _ (x : α → ℂ) => x j

end

private lemma mulVec [Fintype β] (g : ι → Matrix α β ℂ) :
    M.QuasiAdditive (fun i z => g i *ᵥ z) :=
  .of_additive fun _ _ _ => Matrix.mulVec_add ..

variable [Finite α]

private lemma rounding [Fintype β] (g : ι → Matrix β α ℂ) :
    M.Near (q n (matrixGerm M.U g)) (fun i => ComplexDigits.round (g i)ᵀ) :=
  .of_eventually ((q_flicker ..).mono fun _ h => congrFun h)

section

variable [Finite β]

private lemma quasi (g : Matrix β α (UltraGerm M.U ℂ)) : M.QuasiAdditive (q n g) := by
  let := Fintype.ofFinite β
  obtain ⟨g,rfl⟩ := matrixGerm_surjective M.U g
  exact (rounding M n g).symm.quasi ((rd α M n).comp
    ((mulVec M (fun i => (g i)ᵀ)).comp (value β M n)))

private lemma add (g h : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near (q n (g + h)) (fun i x => q n g i x + q n h i x) := by
  let := Fintype.ofFinite β
  obtain ⟨g,rfl⟩ := matrixGerm_surjective M.U g
  obtain ⟨h,rfl⟩ := matrixGerm_surjective M.U h
  rw [← matrixGerm_add]
  refine (rounding M n _).trans (.trans ?_ ((rounding M n g).add (rounding M n h)).symm)
  unfold ComplexDigits.round
  simp only [Matrix.transpose_add, Matrix.add_mulVec]
  exact (rd α M n).map_add
    (fun i (x : ComplexDigits (n i) β) => (g i)ᵀ *ᵥ x.value)
    (fun i (x : ComplexDigits (n i) β) => (h i)ᵀ *ᵥ x.value)

private lemma conjugate (g : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near
      (fun i x => q n (g.map (germConj M.U)) i (ComplexDigits.bar _ _ x))
      (fun i x => ComplexDigits.bar _ _ (q n g i x)) := by
  let := Fintype.ofFinite β
  obtain ⟨g,rfl⟩ := matrixGerm_surjective M.U g
  rw [← matrix_germConj]
  refine ((rounding M n _).comp_right (fun i => ComplexDigits.bar (n i) β)).trans ?_
  have qa : M.QuasiAdditive (fun i => (ComplexDigits.bar (n i) α : _ → _)) := .of_additive fun _ => map_add _
  refine .trans ?_ (qa.map_near (rounding M n g).symm)
  refine .trans ?_ ((bar_rd α M n).comp_right
    (fun i (x : ComplexDigits (n i) β) => (g i)ᵀ *ᵥ x.value))
  unfold ComplexDigits.round
  apply (rd α M n).map_near
  refine ((mulVec M _).map_near (bar_value β M n)).congr_right ?_
  intro i x
  rw [Matrix.star_mulVec, ← Matrix.mulVec_transpose]
  rfl

end

/-! ## Low-high blocks -/

variable {s t : ι → ℕ}

private lemma cut_rd (n s : ℕ) (z : ℂ) :
    Line.cut s (n-s) (Line.rd n z) = Line.rd (n-s) (z / 2 ^ s) := by
  by_cases hs : s ≤ n
  · exact Line.cut_rd (by omega) z
  · rw [show n-s = 0 by omega]
    exact @Subsingleton.elim (ZMod 1 × ZMod 1) _ _ _

private lemma block {f : ∀ i, ComplexDigits (n i) β → ComplexDigits (n i) α}
    (z : ∀ i, ComplexDigits (t i) β → α → ℂ)
    (sz : ∀ j, SubpowerBound M (fun i x => z i x j / 2 ^ s i))
    (near : M.Near (fun i x => ComplexDigits.rd (n i) (z i x))
      (fun i x => f i (ComplexDigits.place 0 (n i) x))) :
    M.BlockThin s t f := by
  refine ((slice α M n (fun _ => s) (n-s)).map_near near).thin ?_
  apply Scale.Thin.pi
  intro j
  exact ((sz j).rd (n-s)).congr fun _ _ => (cut_rd ..).symm

omit [Finite α] in
private lemma speck_mulVec [Fintype β] {g : ι → Matrix β α ℂ}
    (hg : M.Small ((M.dy t / M.dy s) • matrixGerm M.U g)) (f : ∀ i, X i → β → ℂ)
    (hf : ∀ k, SubpowerBound M (fun i x => f i x k / 2 ^ t i)) (j : α) :
    SubpowerBound M (fun i x => ((g i)ᵀ *ᵥ f i x) j / 2 ^ s i) := by
  change SubpowerBound M (fun i x => (∑ k, g i k j * f i x k) / 2 ^ s i)
  simp only [Finset.sum_div]
  refine SubpowerBound.sum Finset.univ fun k =>
    ((SubpowerBound.const (fun i => (2 ^ t i / 2 ^ s i) * g i k j)
      (hg k j)).mul (hf k)).congr fun i x => ?_
  field_simp

omit [Finite α] in
private lemma speck_msg [Fintype β] {g : ι → Matrix β α ℂ}
    (hg : M.Small ((M.dy t / M.dy s) • matrixGerm M.U g)) (j : α) :
    SubpowerBound M (fun i (x : ComplexDigits (t i) β) =>
      ((g i)ᵀ *ᵥ (ComplexDigits.place 0 (n i) x).value) j / 2 ^ s i) := by
  refine speck_mulVec M hg (fun i (x : ComplexDigits (t i) β) => (ComplexDigits.place 0 (n i) x).value) ?_ j
  intro k
  simp only [ComplexDigits.value, ComplexDigits.place_apply]
  exact speck_low M n t fun i (x : ComplexDigits (t i) β) => x k

private lemma msg [Finite β] {g : Matrix β α (UltraGerm M.U ℂ)}
    (hg : M.Small ((M.dy t / M.dy s) • g)) :
    M.BlockThin s t (q n g) := by
  let := Fintype.ofFinite β
  obtain ⟨g,rfl⟩ := matrixGerm_surjective M.U g
  exact block M n _ (speck_msg M n hg)
    ((rounding M n g).symm.comp_right (fun i (x : ComplexDigits (t i) β) => ComplexDigits.place 0 (n i) x))

private lemma wrap_rd (z : ∀ i, X i → α → ℂ)
    (hz : ∀ j, SubpowerBound M (fun i x => z i x j / 2 ^ n i)) :
    M.Near
      (fun i x => z i x - (ComplexDigits.rd (n i) (z i x)).value)
      (fun i x j => fract (z i x j)) := by
  apply Scale.Near.pi
  intro j
  refine (thin_wrap M n (hz j)).congr ?_
  intro i x
  simp only [Pi.sub_apply, ComplexDigits.rd, ComplexDigits.value, wrap_eq, add_sub_cancel_left]

variable [Fintype β]

private lemma wrap_near (g : ι → Matrix β α ℂ) (z : ∀ i, X i → β → ℂ)
    (hz : ∀ j, SubpowerBound M (fun i x => z i x j / 2 ^ n i)) :
    M.Near
      (fun i x => ComplexDigits.rd (n i) ((g i)ᵀ *ᵥ fun j => fract (z i x j)))
      (fun i x => ComplexDigits.rd (n i) ((g i)ᵀ *ᵥ z i x) -
        ComplexDigits.round (g i)ᵀ (ComplexDigits.rd (n i) (z i x))) := by
  refine ((rd α M n).map_near
    ((mulVec M (fun i => (g i)ᵀ)).map_near (wrap_rd M n z hz).symm)).trans ?_
  simp only [Matrix.mulVec_sub, ComplexDigits.round]
  exact (rd α M n).map_sub _ _

private lemma err [Finite γ]
    {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
    (hg : M.Small ((M.dy s)⁻¹ • g))
    (hh : M.Small ((M.dy t / M.dy n) • h)) :
    M.BlockThin s t (fun i x => q n (h * g) i x - q n g i (q n h i x)) := by
  let := Fintype.ofFinite γ
  obtain ⟨g,rfl⟩ := matrixGerm_surjective M.U g
  obtain ⟨h,rfl⟩ := matrixGerm_surjective M.U h
  let z (i : ι) (x : ComplexDigits (t i) γ) := (h i)ᵀ *ᵥ (ComplexDigits.place 0 (n i) x).value
  refine block M n (fun i x => (g i)ᵀ *ᵥ fun j => fract (z i x j)) ?_ ?_
  · refine speck_mulVec M (t := 0) (by simpa only [dy_zero, one_div]) _ ?_
    intro j
    simp only [Pi.zero_apply, pow_zero, div_one]
    exact speck_fract M fun i x => z i x j
  · refine (wrap_near M n g z (speck_msg M n hh)).trans ?_
    apply Scale.Near.of_eventually
    rw [← matrixGerm_mul]
    filter_upwards [q_flicker M.U n g, q_flicker M.U n h,
      q_flicker M.U n (fun i => h i * g i)] with i gi hi mi x
    rw [gi, hi, mi]
    simp only [ComplexDigits.round, z, Matrix.transpose_mul, Matrix.mulVec_mulVec]

end Check

theorem Facts.of_estimates : DigitScale.Facts where
  quasi_slice M n := Check.slice _ M n
  quasi_injectAt M n := Check.inject _ M n
  quasi_q M n := Check.quasi M n
  q_add M n := Check.add M n
  q_germConj M n := Check.conjugate M n
  blockThin_q M n := Check.msg M n
  blockThin_error M := Check.err M _

end DigitScale

end OAI.NumberTheory.Transcendence.Schanuel
