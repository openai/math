module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

/-!
# Real readout boxes in a number field

Diophantine input for constructing marker signals.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
noncomputable section

open NumberField InfinitePlace mixedEmbedding
open scoped ENNReal NNReal nonZeroDivisors

variable {E : Type} [Field E] [NumberField E]

variable (E)

private lemma short : ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ I : (Ideal (𝓞 E))⁰, ∀ f : InfinitePlace E → ℝ≥0,
    ∏ w, f w ^ w.mult = Ideal.absNorm I.1 →
    ∃ a : 𝓞 E, a ∈ I.1 ∧ (a : E) ≠ 0 ∧ ∀ w : InfinitePlace E, w a ≤ C * (f w : ℝ) := by
  classical
  lift minkowskiBound E 1 to ℝ≥0 using (minkowskiBound_lt_top E 1).ne with b hb
  refine ⟨b+1, le_add_self, ?_⟩
  intro I f hf
  let J : (FractionalIdeal (𝓞 E)⁰ E)ˣ := Units.mk0 I.1 <|
    FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero I.2)
  obtain ⟨a, ha, h0, h⟩ := exists_ne_zero_mem_ideal_lt E (f := fun w => (b+1) * f w) J (by
    have hMJ : minkowskiBound E J = (Ideal.absNorm I.1) * (b : ℝ≥0∞) := by
      rw [hb, minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis E J,
        volume_fundamentalDomain_fractionalIdealLatticeBasis E 1]
      simp [J, FractionalIdeal.coeIdeal_absNorm, mul_assoc]
    rw [hMJ, convexBodyLT_volume]
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor E))
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hf, sum_mult_eq]
    rw [mul_comm _ (b:ℝ≥0∞), ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
    gcongr
    · exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
    · exact (lt_add_one b).trans_le (le_self_pow₀ le_add_self Module.finrank_pos.ne'))

  obtain ⟨z, hz, rfl⟩ := (FractionalIdeal.mem_coeIdeal (I := I.1) (𝓞 E)⁰).mp ha
  exact ⟨z, hz, h0, fun w => (h w).le⟩

private lemma mixedApprox : ∃ R : ℝ, 1 ≤ R ∧ ∀ x : mixedSpace E,
    ∃ z : 𝓞 E, ∀ w, normAtPlace w (x - mixedEmbedding E z) ≤ R := by
  classical
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded (latticeBasis E)).subset_closedBall 0
  refine ⟨max R 1, le_max_right _ _, fun x => ?_⟩
  obtain ⟨z, hz⟩ := (mem_span_latticeBasis E).mp (ZSpan.floor (latticeBasis E) x).2
  refine ⟨z, fun w => le_max_of_le_left ?_⟩
  change mixedEmbedding E z = _ at hz
  refine (Finset.le_sup' (fun w => normAtPlace w _) (Finset.mem_univ w)).trans ?_
  rw [← norm_eq_sup'_normAtPlace, ← dist_zero_right]
  apply hR
  rw [hz]
  exact ZSpan.fract_mem_fundamentalDomain _ _

private lemma cover : ∃ C : ℝ, 1 ≤ C ∧ ∀ I : (Ideal (𝓞 E))⁰, ∀ f : InfinitePlace E → ℝ,
    (∀ w, 0 ≤ f w) → ∏ w, f w ^ w.mult = Ideal.absNorm I.1 →
    ∀ x : mixedSpace E, ∃ z : 𝓞 E, z ∈ I.1 ∧
      ∀ w, normAtPlace w (x - mixedEmbedding E z) ≤ C * f w := by
  obtain ⟨C, hC, h⟩ := short E
  obtain ⟨R, hR, g⟩ := mixedApprox E
  refine ⟨R*C, one_le_mul_of_one_le_of_one_le hR (by exact_mod_cast hC), fun I f hf hμ x => ?_⟩
  obtain ⟨a, ha, h0, hb⟩ := h I (fun w => ⟨_, hf w⟩) (by ext; simpa using! hμ)
  obtain ⟨z, hz⟩ := g (x * mixedEmbedding E (a:E)⁻¹)
  refine ⟨z*a, I.val.mul_mem_left _ ha, fun w => ?_⟩
  have := mul_le_mul (hz w) (hb w) (by positivity) (zero_le_one.trans hR)
  rw [← normAtPlace_apply, ← map_mul, sub_mul, mul_assoc, ← map_mul,
    inv_mul_cancel₀ h0, map_one, mul_one, ← map_mul, ← mul_assoc] at this
  exact this

/-- Active real place. -/
abbrev Readout := {v : InfinitePlace E // v.IsReal}

namespace Readout

variable {E} (v : Readout E) {x y : E} {a b r : ℝ}

def σ : E →+* ℝ := embedding_of_isReal v.2

def dim (_ : Readout E) : ℕ := Module.finrank ℚ E - 1

/-- Inactive bounds. -/
def Small (x : E) (b : ℝ) := ∀ w : InfinitePlace E, w ≠ v.1 → w x ≤ b

/-- Active centered at `r`, inactive centered at zero. -/
structure Box (x : E) (r a b : ℝ) : Prop where
  near : |v.σ x - r| ≤ a
  small : v.Small x b

open scoped Classical in
private lemma erased :
    ∑ w ∈ Finset.univ.erase v.1, w.mult = v.dim := by
  rw [dim, ← sum_mult_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ v.1), mult_isReal, Nat.add_sub_cancel]

open Finset in
lemma separation (I : Ideal (𝓞 E)) {z : 𝓞 E} (hz : z ≠ 0)
    (hi : z ∈ I) (h : v.Small z b) :
    (Ideal.absNorm I : ℝ) ≤ |v.σ z| * b ^ v.dim := by
  classical
  have h1 : Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span {z}) :=
    Nat.le_of_dvd (by simpa [Nat.pos_iff_ne_zero, Ideal.absNorm_eq_zero_iff])
      (map_dvd _ (Ideal.dvd_iff_le.mpr (by simpa using hi)))
  have hprod := prod_eq_abs_norm (z : E)
  apply le_trans (Nat.cast_le.mpr h1)
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  rw [← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast] at hprod
  rw [← hprod, ← mul_prod_erase _ _ (mem_univ v.1), mult_isReal, pow_one,
      ← Real.norm_eq_abs, σ, norm_embedding_of_isReal, ← erased v, ← prod_pow_eq_pow_sum]
  gcongr
  exact h _ (mem_erase.mp ‹_›).1

open Finset in
lemma covering : ∃ C : ℝ, 1 ≤ C ∧
    ∀ I : (Ideal (𝓞 E))⁰, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * b ^ v.dim = Ideal.absNorm I.val →
      ∀ t : 𝓞 E, ∀ r : ℝ, ∃ z : 𝓞 E, t-z ∈ I.val ∧ v.Box z r (C*a) (C*b) := by
  classical
  obtain ⟨C, hC, h⟩ := cover E
  refine ⟨C, hC, fun I a b ha hb hdet t r => ?_⟩
  let f w := if w = v.1 then a else b
  have hvol : ∏ w, f w ^ w.mult = Ideal.absNorm I.val := by
    rw [← mul_prod_erase _ _ (mem_univ v.1), mult_isReal, pow_one, ← hdet,
      ← v.erased, ← prod_pow_eq_pow_sum]
    congr 1
    · simp [f]
    refine prod_congr rfl fun w hw => ?_
    simp [f, (mem_erase.mp hw).1]
  let x : mixedSpace E := (fun w => if w.val = v.1 then r else 0, 0)
  obtain ⟨y, hy, hb⟩ := h I f (by intro w; unfold f; split <;> assumption) hvol
    (mixedEmbedding E t - x)
  refine ⟨t-y, by simpa using hy, ⟨?_, ?_⟩⟩
  · specialize hb v.1
    rw [normAtPlace_apply_of_isReal v.2, sub_right_comm, ← map_sub] at hb
    simpa [x, f, σ, mixedEmbedding] using hb
  · intro w hw
    specialize hb w
    rw [sub_right_comm, ← map_sub] at hb
    rw [← normAtPlace_apply]
    rcases isReal_or_isComplex w with hv|hv
    · simpa [normAtPlace_apply_of_isReal hv, x, f, hw] using hb
    · simpa [normAtPlace_apply_of_isComplex hv, x, f, hw] using hb

variable {v} {a' b' r' : ℝ}

section
omit [NumberField E]

lemma Small.sub (hx : v.Small x b) (hy : v.Small y b') :
    v.Small (x-y) (b+b') :=
  fun w hw => (w.1.sub_le_add _ _).trans (add_le_add (hx w hw) (hy w hw))

lemma Box.mono (hx : v.Box x r a b) (ha : a ≤ a') (hb : b ≤ b') : v.Box x r a' b' :=
  ⟨hx.near.trans ha, fun w hw => (hx.small w hw).trans hb⟩

lemma Box.add (hx : v.Box x r a b) (hy : v.Box y r' a' b') :
    v.Box (x+y) (r+r') (a+a') (b+b') :=
  ⟨by rw [map_add, add_sub_add_comm]; exact (abs_add_le _ _).trans (add_le_add hx.near hy.near),
    fun w hw => (w.1.add_le _ _).trans (add_le_add (hx.small w hw) (hy.small w hw))⟩

lemma Box.sub (hx : v.Box x r a b) (hy : v.Box y r' a' b') :
    v.Box (x-y) (r-r') (a+a') (b+b') :=
  ⟨by rw [map_sub, sub_sub_sub_comm]; exact (abs_sub _ _).trans (add_le_add hx.near hy.near),
    hx.small.sub hy.small⟩

end

/-- Few same-class elements in any box. -/
lemma box_card (I : (Ideal (𝓞 E))⁰) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {S : Set (𝓞 E)} (h : ∀ z ∈ S, v.Box z r a b)
    (hi : ∀ z ∈ S, ∀ w ∈ S, z-w ∈ I.1) :
    S.Finite ∧ (S.ncard : ℝ) ≤ 1 + (a+a) * (b+b)^v.dim / Ideal.absNorm I.1 := by
  let c : ℝ := (b+b)^v.dim / Ideal.absNorm I.1
  have hn : (0:ℝ) < Ideal.absNorm I.1 := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  have hc : 0 ≤ c := by unfold c; positivity
  let Y (z : S) := (v.σ z.1 - r + a) * c
  have Y0 z : 0 ≤ Y z :=
    mul_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp (h _ z.2).near).1) hc
  let f (z : S) : Fin (⌊(a+a)*c⌋₊ + 1) :=
    ⟨⌊Y z⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (add_le_add_left ((le_abs_self _).trans (h _ z.2).near) _) hc))⟩
  have hf : Function.Injective f := by
    intro z w e
    by_contra ne
    have sep : 1 ≤ |Y z - Y w| := by
      unfold Y
      rw [← sub_mul, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, ← map_sub, abs_mul,
        abs_of_nonneg hc, ← mul_div_assoc, one_le_div hn]
      exact separation v _ (sub_ne_zero.mpr (Subtype.coe_injective.ne ne)) (hi _ z.2 _ w.2)
        ((h _ z.2).small.sub (h _ w.2).small)
    have he : ⌊Y z⌋₊ = ⌊Y w⌋₊ := congrArg Fin.val e
    apply sep.not_gt
    have bd {z w} (he : ⌊Y z⌋₊ = ⌊Y w⌋₊) : Y z - Y w < 1 :=
      sub_lt_iff_lt_add'.mpr ((Nat.lt_floor_add_one _).trans_le (he ▸
        add_le_add_left (Nat.floor_le (Y0 w)) _))
    exact abs_sub_lt_iff.mpr ⟨bd he, bd he.symm⟩
  have := Finite.of_injective f hf
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq, mul_div_assoc, add_comm]
  apply le_trans (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ hf))
  simpa using Nat.floor_le (mul_nonneg (add_nonneg ha ha) hc)


variable (v)

/-- Dithered equivariant rounding. The threshold can be chosen among N values.
For each input, all but O(1) thresholds obey **all** the equivariances at that input,
even though the shifts needn't form a group. This is used at the commutator
of the two shears in L5. -/
lemma dither : ∃ D : ℝ, 1 ≤ D ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a*b^v.dim=1 →
    ∀ N : ℕ, ∀ ε : ℝ, 0 ≤ ε → N * (2*ε) ≤ 1 →
    ∃ Q : Fin N → ℝ → 𝓞 E, (∀ i x, v.Box (Q i x) x (D*a) (D*b)) ∧ ∀ x,
      ∃ S : Finset (Fin N), (S.card:ℝ) ≤ D ∧ ∀ i ∉ S, ∀ y, ∀ z : 𝓞 E,
        v.Box z (y-x) (ε*a) (ε*b) → Q i y = Q i x + z := by
  classical
  obtain ⟨C, hC, h⟩ := covering v
  let R := C+1
  have hR : C ≤ R := le_add_of_nonneg_right zero_le_one
  let B := 1 + ((R+R) * (R+R)^v.dim)
  refine ⟨max R B, le_max_of_le_left (hC.trans hR),
      fun a b ha hb hv N ε hε hN => ?_⟩
  let L x t := {z : 𝓞 E | v.Box z x (t*a) (t*b)}
  have mono x : Monotone (L x) :=
    fun _ _ le _ hx => Box.mono hx (by gcongr) (by gcongr)
  have cnt x : (L x R).Finite ∧ ((L x R).ncard:ℝ) ≤ B := by
    have hr := zero_le_one.trans (hC.trans hR)
    have := v.box_card 1 (mul_nonneg hr ha) (mul_nonneg hr hb)
      (S := L x R) (r := x) (fun _ hx => hx) (by simp)
    rw [← add_mul, ← add_mul, mul_pow, mul_mul_mul_comm _ a, hv] at this
    simpa [B] using this
  let t (i : Fin N) := C + (i.val:ℝ) * (2*ε) + ε
  have thi i : t i + ε ≤ R := by
    have h : ((i.val:ℝ)+1)*(2*ε) ≤ 1 := le_trans (by gcongr; exact_mod_cast i.isLt) hN
    unfold t R
    linarith
  have tm i : t i ≤ R := le_trans (le_add_of_nonneg_right hε) (thi i)
  have nt i x : (L x (t i)).Nonempty := by
    obtain ⟨z, _, hz⟩ := h 1 a b ha hb (by simpa) 0 x
    have hc : C ≤ t i := by unfold t; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
    exact ⟨z, mono _ hc hz⟩
  choose Q hQ hmin using fun i x =>
    Set.exists_min_image _ (fun z : 𝓞 E => v.σ z) ((cnt x).1.subset (mono _ (tm i))) (nt i x)
  refine ⟨Q, fun i x => mono _ ((tm i).trans (le_max_left ..)) (hQ i x), fun x => ?_⟩
  let S := Finset.univ.filter fun i => ¬ L x (t i + ε) ⊆ L x (t i - ε)
  refine ⟨S, ?_, ?_⟩
  · choose f h1 h2 using fun i : S => Set.not_subset.mp (Finset.mem_filter.mp i.2).2
    have ne : Pairwise (Function.onFun (· ≠ ·) f) := by
      suffices H : ∀ i j : S, i < j → f i ≠ f j by
        exact fun i j h => (lt_or_gt_of_ne h).elim (H i j) fun g => Ne.symm (H j i g)
      intro i j hij e
      apply h2 j
      have hs : t i + ε ≤ t j - ε := by
        have : (i.val.val:ℝ)+1 ≤ (j.val.val:ℝ) := by exact_mod_cast hij
        unfold t
        linarith [mul_le_mul_of_nonneg_right this hε]
      exact mono _ hs (e ▸ h1 i)
    refine le_max_of_le_right (le_trans ?_ (cnt x).2)
    rw [Nat.cast_le, ← Nat.card_eq_finsetCard, ← Set.ncard_range_of_injective (Function.injective_iff_pairwise_ne.mpr ne)]
    apply Set.ncard_le_ncard _ (cnt x).1
    rintro _ ⟨i, rfl⟩
    exact mono _ (thi _) (h1 i)
  · intro i hi y z hz
    have st : L x (t i + ε) ⊆ L x (t i - ε) := by simpa [S] using hi
    have hm := hmin i x (Q i y - z) (mono x (sub_le_self _ hε) (st (by
      simpa [add_mul, L] using Box.sub (hQ i y) hz)))
    have hm' := hmin i y (Q i x + z) (by
      simpa [sub_mul, L] using Box.add (st (mono x (le_add_of_nonneg_right hε) (hQ i x))) hz)
    apply Subtype.ext
    apply v.σ.injective
    apply le_antisymm hm'
    simpa using le_sub_iff_add_le.mp (by simpa using hm)


end Readout
end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
