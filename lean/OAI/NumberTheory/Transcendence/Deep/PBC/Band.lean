module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Filtration

/-!
# Controlling products of Laurent bands

For the proper-base-change calculation on the projective line. We have two
rings (charts) in a common overring, with an element `t` on the first whose
inverse is on the second. Every element of the overring after multiplication
by a sufficient power of `t` or of `t⁻¹` lives on the corresponding chart;
and the overring is integral over the base with `t` and `t⁻¹` adjoined.

In this situation one can arrange finite submodules "wide" enough so as to
absorb products. We use this to solve a factorization equation using just
a finite system of polynomial equations on the base. We also use finite
coefficients plus Krull intersection for lifting compatible idempotents
to a common element.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PBC.Laurent

open Submodule

variable (R : Type*) [CommRing R] {D : Type*} [CommRing D] [Algebra R D]

def term (t : Dˣ) (i : ℤ) : D := ↑(t ^ i)

def band (t : Dˣ) (s : Set ℤ) : Submodule R D := span R (term t '' s)

variable {R} {t : Dˣ} {s : Set ℤ}

theorem term_add (t : Dˣ) (i j : ℤ) : term t (i + j) = term t i * term t j := by
  rw [term, zpow_add, Units.val_mul]
  rfl

theorem term_mem {i : ℤ} (h : i ∈ s) : term t i ∈ band R t s :=
  subset_span ⟨_, h, rfl⟩

theorem one_le_band (h : 0 ∈ s) : 1 ≤ band R t s :=
  one_le.mpr (by simpa [term] using term_mem (R := R) (t := t) h)

theorem band_mono : Monotone (band R t) :=
  fun _ _ h => span_mono (Set.image_mono h)

theorem band_fg (hs : s.Finite) : (band R t s).FG :=
  fg_span (hs.image _)

theorem band_union (s s' : Set ℤ) : band R t (s ∪ s') = band R t s ⊔ band R t s' := by
  rw [band, Set.image_union, span_union]
  rfl

theorem band_mul_le {v w : Set ℤ} (h : ∀ i ∈ s, ∀ j ∈ v, i + j ∈ w) :
    band R t s * band R t v ≤ band R t w := by
  rw [band, band, span_mul_span, span_le]
  rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  beta_reduce
  rw [← term_add]
  exact term_mem (h i hi j hj)

theorem band_mul_full : band R t s * band R t Set.univ ≤ band R t Set.univ :=
  band_mul_le (fun _ _ _ _ => trivial)

theorem le_full (U : Submodule R D) : U ≤ band R t Set.univ * U := by
  simpa using mul_le_mul' (one_le_band (t := t) (Set.mem_univ _)) (le_refl U)

/-- The base subalgebra adjoined all powers of the parameter. -/
def base (R : Type*) [CommRing R] [Algebra R D] (t : Dˣ) : Subalgebra R D :=
  (band R t Set.univ).toSubalgebra (one_le.mp (one_le_band trivial))
    (fun _ _ hx hy => mul_le.mp band_mul_full _ hx _ hy)

theorem term_mem_base (i : ℤ) : term t i ∈ base R t :=
  term_mem (Set.mem_univ _)

/-- The integral case: we can enlarge any finite submodule to one
that absorbs products up to Laurent coefficients. -/
theorem enlarge (hint : ∀ x : D, IsIntegral (base R t) x)
    {U : Submodule R D} (hU : U.FG) :
    ∃ W : Submodule R D, W.FG ∧ U ≤ W ∧ W * W ≤ band R t Set.univ * W := by
  obtain ⟨s, hs, rfl⟩ := fg_def.mp hU
  let S := base R t
  let L := Algebra.adjoin S s
  obtain ⟨g, hg, hg'⟩ := fg_def.mp (fg_adjoin_of_finite hs (fun x _ => hint x))
  change span S g = L.toSubmodule at hg'
  let W := span R (s ∪ g)
  have hw : W ≤ L.toSubmodule.restrictScalars R := by
    apply span_le.mpr
    rintro x (hx | hx)
    · exact Algebra.subset_adjoin hx
    · change x ∈ L.toSubmodule
      rw [← hg']
      exact subset_span hx
  refine ⟨W, fg_span (hs.union hg), span_mono Set.subset_union_left, ?_⟩
  suffices ∀ z ∈ span S g, z ∈ band R t Set.univ * W by
    rw [hg'] at this
    exact mul_le.mpr (fun x hx y hy => this _ (L.mul_mem (hw hx) (hw hy)))
  intro z hz
  induction hz using span_induction with
  | mem x hx => exact le_full W (subset_span (Or.inr hx))
  | zero => exact zero_mem _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have : r.val * x ∈ band R t Set.univ * (band R t Set.univ * W) :=
      mul_mem_mul r.property hx
    rw [← mul_assoc] at this
    exact (mul_le_mul' band_mul_full le_rfl) this

variable {W : Submodule R D}

theorem full_mul (h : W * W ≤ band R t Set.univ * W) :
    (band R t Set.univ * W) * (band R t Set.univ * W) ≤ band R t Set.univ * W := by
  rw [mul_mul_mul_comm]
  refine (mul_le_mul' band_mul_full h).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul' band_mul_full le_rfl

private theorem full_pow (h : W * W ≤ band R t Set.univ * W) (h1 : 1 ≤ W)
    {V : Submodule R D} (hv : V ≤ band R t Set.univ * W) (n : ℕ) :
    V ^ n ≤ band R t Set.univ * W := by
  induction n with
  | zero => rw [pow_zero]; exact h1.trans (le_full W)
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih hv).trans (full_mul h)

private theorem full_iSup :
    band R t Set.univ = ⨆ n : ℤ, band R t (Set.Icc (-n) n) := by
  refine le_antisymm (span_le.mpr ?_) (iSup_le (fun _ => band_mono (Set.subset_univ _)))
  rintro _ ⟨i, _, rfl⟩
  exact mem_iSup_of_mem |i| (term_mem ⟨neg_abs_le _, le_abs_self _⟩)

private theorem bounded {U : Submodule R D} (hu : U.FG)
    (h : U ≤ band R t Set.univ * W) (n₀ : ℤ) :
    ∃ n ≥ n₀, U ≤ band R t (Set.Icc (-n) n) * W := by
  rw [full_iSup, iSup_mul] at h
  have mono : Monotone (fun n => band R t (Set.Icc (-n) n) * W) :=
    fun _ _ h => mul_le_mul' (band_mono (Set.Icc_subset_Icc (neg_le_neg h) h)) le_rfl
  rw [fg_iff_compact, isCompactElement_iff_le_of_directed_sSup_le] at hu
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    hu _ (Set.range_nonempty _) mono.directed_le.directedOn_range h
  exact ⟨max n₀ n, le_max_left .., hn.trans (mono (le_max_right ..))⟩

/-- All elements tend into `A` as one goes to high powers, and into `B` in
the other direction. -/
def Tails (t : Dˣ) (A B : Submodule R D) : Prop :=
  ∀ x : D, ∃ n : ℤ, ∀ i ≥ n, term t i * x ∈ A ∧ term t (-i) * x ∈ B

variable {A B : Submodule R D}

theorem Tails.uniform (h : Tails t A B) (hw : W.FG) (c : ℤ) :
    ∃ n ≥ c, band R t (Set.Ici n) * W ≤ A ∧ band R t (Set.Iic (-n)) * W ≤ B := by
  obtain ⟨g, hg, rfl⟩ := fg_def.mp hw
  choose f hf using h
  obtain ⟨b, hb⟩ := (hg.image f).bddAbove
  have hb' (x) (hx : x ∈ g) : f x ≤ max c b :=
    (hb (Set.mem_image_of_mem f hx)).trans (le_max_right ..)
  refine ⟨_, le_max_left c b, ?_, ?_⟩
  · rw [band, span_mul_span, span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, x, hx, rfl⟩
    exact (hf x i ((hb' x hx).trans hi)).1
  · rw [band, span_mul_span, span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, x, hx, rfl⟩
    have : max c b ≤ -i := by rw [Set.mem_Iic] at hi; omega
    simpa using (hf x (-i) ((hb' x hx).trans this)).2

/-- Any finite-generator band is covered by A, B, and a finite remainder. -/
theorem Tails.finite_remainder (h : Tails t A B) (hw : W.FG) :
    ∃ V : Submodule R D, V.FG ∧ band R t Set.univ * W ≤ A ⊔ B ⊔ V := by
  obtain ⟨n, _, ha, hb⟩ := h.uniform hw 0
  have : Set.univ = Set.Ici n ∪ Set.Iic (-n) ∪ Set.Icc (-n) n := by
    ext
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_Icc, true_iff]
    omega
  rw [this, band_union, band_union, Submodule.sup_mul, Submodule.sup_mul]
  exact ⟨_, (band_fg (Set.finite_Icc ..)).mul hw, sup_le_sup (sup_le_sup ha hb) le_rfl⟩

private theorem across {n c : ℤ} :
    band R t (Set.Icc c n) * band R t (Set.Icc (-n) (-c)) *
      band R t (Set.Icc (-c) c) ≤ band R t (Set.Icc (-n) n) := by
  have mid : band R t (Set.Icc c n) * band R t (Set.Icc (-n) (-c)) ≤
      band R t (Set.Icc (c - n) (n - c)) :=
    band_mul_le (by simp only [Set.mem_Icc]; intros; omega)
  exact (mul_le_mul' mid le_rfl).trans
    (band_mul_le (by simp only [Set.mem_Icc]; intros; omega))

/-- A three-band window. It is large enough to contain an arbitrary power
of the finite middle band; furthermore the product of its high and low
bands fits inside it even after a bounded shift (product with U). -/
theorem window (h : Tails t A B) (hint : ∀ x : D, IsIntegral (base R t) x)
    {U : Submodule R D} (hU : U.FG) (h1 : 1 ≤ U) (m : ℕ) :
    ∃ M Y Z : Submodule R D, U ≤ M ∧ Y ≤ A ∧ Z ≤ B ∧ (Y ⊔ Z ⊔ M).FG ∧
      M ^ m ≤ Y ⊔ Z ⊔ M ∧ Y * Z * U ≤ Y ⊔ Z ⊔ M := by
  obtain ⟨W, hw, huw, hmul⟩ := enlarge hint hU
  have h1w := h1.trans huw
  -- Choose cutoff c, controlling tails and also triple products of generators.
  obtain ⟨c₀, hc₀, ha, hb⟩ := h.uniform hw 0
  obtain ⟨c, hc, hc'⟩ :=
    bounded (hw.pow 3) (full_pow hmul h1w (le_full W) 3) c₀
  have hcpos := hc₀.trans hc
  let M := band R t (Set.Icc (-c) c) * W
  have hf : M.FG := (band_fg (Set.finite_Icc ..)).mul hw
  have hp := full_pow hmul h1w (V := M) (mul_le_mul' (band_mono (Set.subset_univ _)) le_rfl) m
  -- Larger cutoff n, controlling the fixed power.
  obtain ⟨n, hn, hn'⟩ := bounded (hf.pow m) hp c
  let hi := band R t (Set.Icc c n)
  let lo := band R t (Set.Icc (-n) (-c))
  have heq : hi * W ⊔ lo * W ⊔ M = band R t (Set.Icc (-n) n) * W := by
    have : Set.Icc c n ∪ Set.Icc (-n) (-c) ∪ Set.Icc (-c) c = Set.Icc (-n) n := by
      ext; simp only [Set.mem_union, Set.mem_Icc]; omega
    rw [← this, band_union, band_union, Submodule.sup_mul, Submodule.sup_mul]
  refine ⟨M, hi * W, lo * W, ?_, ?_, ?_, ?_⟩
  · unfold M
    simpa using mul_le_mul' (one_le_band (t := t) (s := Set.Icc (-c) c)
      ⟨by omega, hcpos⟩) huw
  · exact (mul_le_mul' (band_mono (fun _ hx => hc.trans hx.1)) le_rfl).trans ha
  · exact (mul_le_mul' (band_mono (fun _ hx => hx.2.trans (neg_le_neg hc))) le_rfl).trans hb
  · rw [heq]
    refine ⟨(band_fg (Set.finite_Icc ..)).mul hw, hn', ?_⟩
    calc
      _ ≤ hi * W * (lo * W) * W := mul_le_mul' le_rfl huw
      _ = hi * lo * W ^ 3 := by rw [mul_mul_mul_comm hi, mul_assoc, pow_succ, pow_two]
      _ ≤ hi * lo * (band R t (Set.Icc (-c) c) * W) := mul_le_mul' le_rfl hc'
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul' across le_rfl

/-! ## Choosing the module to preserve congruences; Noetherian descent -/

variable {I : Ideal R}

/-- Finitely many elements, and a pair of errors zero mod I, may be gathered
in a finite module without losing the congruences. -/
theorem gather {G : Set D} (hG : G.Finite) {x y : D}
    (hx : x ∈ I • (⊤ : Submodule R D)) (hy : y ∈ I • (⊤ : Submodule R D)) :
    ∃ U : Submodule R D, U.FG ∧ G ⊆ U ∧ x ∈ I • U ∧ y ∈ I • U := by
  have aux {z : D} (hz : z ∈ I • (⊤ : Submodule R D)) :
      ∃ U : Submodule R D, U.FG ∧ z ∈ I • U := by
    refine smul_induction_on hz (fun r hr a _ =>
      ⟨_, fg_span (Set.finite_singleton a), smul_mem_smul hr (subset_span rfl)⟩) ?_
    rintro a b ⟨V, hv, ha⟩ ⟨W, hw, hb⟩
    exact ⟨_, hv.sup hw, add_mem (smul_mono le_rfl le_sup_left ha)
      (smul_mono le_rfl le_sup_right hb)⟩
  obtain ⟨V, hv, h⟩ := aux hx
  obtain ⟨W, hw, h'⟩ := aux hy
  exact ⟨_, (fg_span hG).sup (hv.sup hw), span_le.mp le_sup_left,
    smul_mono le_rfl (le_sup_left.trans le_sup_right) h,
    smul_mono le_rfl (le_sup_right.trans le_sup_right) h'⟩

section
open Filter

private abbrev small (s : Finset R) : Subalgebra ℤ R := Algebra.adjoin ℤ (s : Set R)

private theorem eventually_span {x : D} {g : Set D} (hx : x ∈ span R g) :
    ∀ᶠ s : Finset R in atTop, x ∈ span (small s) g := by
  induction hx using span_induction with
  | mem _ h => exact Eventually.of_forall (fun _ => subset_span h)
  | zero => exact Eventually.of_forall (fun _ => zero_mem _)
  | add _ _ _ _ hx hy => exact (hx.and hy).mono (fun _ h => add_mem h.1 h.2)
  | smul r _ _ hx =>
    filter_upwards [eventually_finset_mem_atTop r, hx] with s hr h
    exact smul_mem _ (⟨r, Algebra.subset_adjoin hr⟩ : small s) h

private theorem eventually_error {x : D} {g : Set D} (hx : x ∈ I • span R g) :
    ∀ᶠ s : Finset R in atTop, x ∈ I.comap (algebraMap (small s) R) • span (small s) g := by
  refine smul_induction_on hx ?_ (fun _ _ ha hb =>
    (ha.and hb).mono (fun _ h => add_mem h.1 h.2))
  intro r hr x hx'
  filter_upwards [eventually_finset_mem_atTop r, eventually_span hx'] with s hs h
  have : (⟨r, Algebra.subset_adjoin hs⟩ : small s) ∈ I.comap (algebraMap (small s) R) := hr
  exact smul_mem_smul this h

private theorem eventually_span_finite {g G : Set D} (hG : G.Finite) (h : G ⊆ span R g) :
    ∀ᶠ s : Finset R in atTop, G ⊆ span (small s) g :=
  hG.eventually_all.mpr (fun _ hx => eventually_span (h hx))

/-- A module as in `enlarge` can be found over a finite type subring of the
base, retaining congruences on a pair of errors. -/
theorem finite_enlarge (hint : ∀ x : D, IsIntegral (base R t) x)
    {G : Set D} (hG : G.Finite) {x y : D}
    (hx : x ∈ I • (⊤ : Submodule R D)) (hy : y ∈ I • (⊤ : Submodule R D)) :
    ∃ (S : Subalgebra ℤ R), S.FG ∧ ∃ W : Submodule S D,
      W.FG ∧ G ⊆ W ∧ W * W ≤ band S t Set.univ * W ∧
      x ∈ I.comap (algebraMap S R) • W ∧ y ∈ I.comap (algebraMap S R) • W := by
  classical
  obtain ⟨U, hu, hgu, hxu, hyu⟩ := gather hG hx hy
  obtain ⟨W, hw, huw, hm⟩ := enlarge hint hu
  obtain ⟨g, hg, rfl⟩ := fg_def.mp hw
  rw [band, span_mul_span, span_mul_span, span_le] at hm
  obtain ⟨s, hs, hm', hx', hy'⟩ :=
    ((eventually_span_finite hG (hgu.trans huw)).and
      ((eventually_span_finite (hg.mul hg) hm).and
        ((eventually_error (smul_mono le_rfl huw hxu)).and
          (eventually_error (smul_mono le_rfl huw hyu))))).exists
  refine ⟨small s, Subalgebra.fg_adjoin_finset _, _, fg_span hg, hs, ?_, hx', hy'⟩
  rwa [band, span_mul_span, span_mul_span, span_le]

end

/-! ## Lifting matching idempotents up to congruence

An application of Krull intersection on the finite obstruction module.
-/

private theorem krull {L : Type*} [AddCommGroup L] [Module R L] [IsNoetherianRing R]
    {V N : Submodule R L} (hv : V.FG) {x : L} (h : ∀ n : ℕ, x ∈ N ⊔ I ^ n • V) :
    ∃ r ∈ I, (1 - r) • x ∈ N := by
  let Q := V.map N.mkQ
  have : Module.Finite R Q := Module.Finite.iff_fg.mpr (hv.map _)
  have hq (n : ℕ) : N.mkQ x ∈ I ^ n • Q := by
    unfold Q
    rw [← map_smul'', ← mem_comap, comap_map_mkQ]
    exact h n
  let y : Q := ⟨N.mkQ x, by simpa using hq 0⟩
  obtain ⟨r, hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff y).mp
    ((mem_iInf _).mpr (fun n => (mem_smul_top_iff ..).mpr (hq n)))
  refine ⟨r, r.property, ?_⟩
  rw [sub_smul, one_smul, ← Submodule.Quotient.eq]
  change N.mkQ x = N.mkQ ((r : R) • x)
  rw [map_smul]
  exact congrArg Subtype.val hr.symm

private def roundIdem (x : D) : D := 3 * x ^ 2 - 2 * x ^ 3

private theorem mul_small (hm : W * W ≤ W) {x y : D}
    (hx : x ∈ I • W) (hy : y ∈ W) : x * y ∈ I • W := by
  apply (show (I • W) * W ≤ I • W by
    rw [smul_mul_assoc]
    exact smul_mono le_rfl hm)
  exact mul_mem_mul hx hy

private theorem error_small (hm : W * W ≤ W)
    {a x : D} (ha : a ∈ W) (he : a ^ 2 - a ∈ I • W) (hx : x - a ∈ I • W) :
    x ∈ W ∧ x ^ 2 - x ∈ I • W := by
  have hx' : x ∈ W := by
    simpa using add_mem (smul_le_right hx) ha
  refine ⟨hx', ?_⟩
  rw [show x ^ 2 - x = (a ^ 2 - a) + (x - a) * (x + a) - (x - a) by ring]
  exact sub_mem (add_mem he (mul_small hm hx (add_mem hx' ha))) hx

private theorem round_mod (hm : W * W ≤ W)
    {a : D} (ha : a ∈ W) (he : a ^ 2 - a ∈ I • W) (n : ℕ) :
    roundIdem^[n] a - a ∈ I • W := by
  induction n with
  | zero => simp
  | succ n ih =>
    let x := roundIdem^[n] a
    obtain ⟨hx, hx'⟩ := error_small hm ha he ih
    rw [Function.iterate_succ_apply',
      show roundIdem x - a = x - a + (x ^ 2 - x) - (x ^ 2 - x) * (x + x) by unfold roundIdem; ring]
    exact sub_mem (add_mem ih hx') (mul_small hm hx' (add_mem hx hx))

/-- Iterating improves a congruence between approximate idempotents. -/
private theorem round_congr (hm : W * W ≤ W)
    {a b : D} (ha : a ∈ W) (he : a ^ 2 - a ∈ I • W) (hd : a - b ∈ I • W) (n : ℕ) :
    roundIdem^[n] a - roundIdem^[n] b ∈ I ^ (n + 1) • W := by
  induction n with
  | zero => simpa
  | succ n ih =>
    let x := roundIdem^[n] a
    let y := roundIdem^[n] b
    have h : x - y ∈ I • W := smul_mono (Ideal.pow_le_self n.succ_ne_zero) le_rfl ih
    obtain ⟨hx, hex⟩ := error_small hm ha he (round_mod hm ha he n)
    obtain ⟨_, hey⟩ := error_small hm hx hex (show y - x ∈ I • W by simpa using neg_mem h)
    let z := (x - y) * (x - y) - (3 : ℕ) • ((x ^ 2 - x) + (y ^ 2 - y))
    have hz : z ∈ I • W :=
      sub_mem (mul_small hm h (smul_le_right h)) (nsmul_mem (add_mem hex hey) _)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show roundIdem x - roundIdem y = (x - y) * z by dsimp only [roundIdem, z]; ring]
    have : (x - y) * z ∈ (I ^ (n + 1) • W) * (I • W) := mul_mem_mul ih hz
    rw [smul_mul_smul_comm, ← pow_succ] at this
    exact smul_mono le_rfl hm this

/-- The obstruction class is unchanged by rounding if the corrections
are in N. Yet it is driven arbitrarily deep in the finite obstruction
module, so killed by some 1-r. -/
private theorem obstruction [IsNoetherianRing R]
    {M V N : Submodule R D} {a b : D}
    (hm : M * M ≤ M) (hv : V.FG) (hov : I • M ≤ N ⊔ V)
    (ha : a ∈ M) (he : a ^ 2 - a ∈ I • M) (hd : a - b ∈ I • M)
    (hfix : ∀ n, (roundIdem^[n] a - a) - (roundIdem^[n] b - b) ∈ N) :
    ∃ r ∈ I, (1 - r) • (a - b) ∈ N := by
  apply krull hv
  intro n
  have hle : I ^ (n + 1) • M ≤ N ⊔ I ^ n • V := by
    rw [pow_succ, mul_smul (I ^ n) I M]
    refine (smul_mono (le_refl (I ^ n)) hov).trans ?_
    rw [Submodule.smul_sup]
    exact sup_le_sup smul_le_right le_rfl
  specialize hfix n
  rw [sub_sub_sub_comm] at hfix
  simpa using sub_mem (hle (round_congr hm ha he hd n)) (mem_sup_left hfix)

private theorem smul_restrict (S : Subalgebra ℤ R) :
    I.comap (algebraMap S R) • A.restrictScalars S ≤ (I • A).restrictScalars S := by
  refine smul_le.mpr ?_
  intro r hr x hx
  change (r : R) • x ∈ I • A
  exact smul_mem_smul (show (r : R) ∈ I from hr) (show x ∈ A from hx)

/-- Matching idempotents on the two reduced-mod-I charts are represented
by a common element. Only the base ideal needs to be in the radical (Jacobson);
passing through finite type coefficient data lets us use Krull intersection. -/
theorem lift_matching (h : Tails t A B)
    (hint : ∀ x : D, IsIntegral (base R t) x)
    (hm : A * A ≤ A) (hm' : B * B ≤ B) (hI : ∀ r ∈ I, IsUnit (1 - r))
    {a b : D} (ha : a ∈ A) (hb : b ∈ B)
    (he : a ^ 2 - a ∈ I • A) (he' : b ^ 2 - b ∈ I • B)
    (hd : a - b ∈ I • (⊤ : Submodule R D)) :
    ∃ z, a - z ∈ I • A ∧ b - z ∈ I • B := by
  obtain ⟨S, hs, W, hw, hw₁, hw₂, hew, hdw⟩ := finite_enlarge hint (Set.finite_singleton a)
    (smul_mono (le_refl I) le_top he) hd
  have : Algebra.FiniteType ℤ S := S.fg_iff_finiteType.mp hs
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  let J := I.comap (algebraMap S R)
  let N := (I • A ⊔ I • B).restrictScalars S
  let M := band S t Set.univ * W
  obtain ⟨V, hv, hv'⟩ :=
    (show Tails t (A.restrictScalars S) (B.restrictScalars S) from h).finite_remainder hw
  have hov : J • M ≤ N ⊔ V := by
    refine (smul_mono (le_refl J) hv').trans ?_
    rw [Submodule.smul_sup, Submodule.smul_sup]
    apply sup_le_sup _ smul_le_right
    apply sup_le
    · refine (smul_restrict S).trans ?_
      exact restrictScalars_mono S le_sup_left
    · refine (smul_restrict S).trans ?_
      exact restrictScalars_mono S le_sup_right
  have hfix (n : ℕ) : (roundIdem^[n] a - a) - (roundIdem^[n] b - b) ∈ I • A ⊔ I • B :=
    sub_mem (mem_sup_left (round_mod hm ha he n)) (mem_sup_right (round_mod hm' hb he' n))
  obtain ⟨r, hr, hr'⟩ :=
    obstruction (full_mul hw₂) hv hov (le_full W (hw₁ rfl))
      (smul_mono le_rfl (le_full W) hew) (smul_mono le_rfl (le_full W) hdw) hfix
  change (1 - (r : R)) • (a - b) ∈ I • A ⊔ I • B at hr'
  obtain ⟨u, hu, v, hv', huv⟩ :=
    mem_sup.mp ((smul_mem_iff_of_isUnit _ (hI (r : R) hr)).mp hr')
  refine ⟨a - u, by simpa, ?_⟩
  rw [show b - (a - u) = -v by rw [← neg_sub, sub_right_comm, ← huv]; ring]
  exact neg_mem hv'

end OAI.NumberTheory.Transcendence.Deep.PBC.Laurent
