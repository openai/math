module

public import OAI.NumberTheory.Langlands.PNT.Sharp
public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.DegreeOne
import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import OAI.NumberTheory.Langlands.PNT.PrimeTrivial
import OAI.NumberTheory.Langlands.PNT.Operations

/-! Trivial counting bounds for finite places. Omitting higher-degree places. -/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Finset Real _root_.Filter

variable {K : Type} [Field K] [NumberField K]
    {s : Finset (FinPlace K)} {v w : FinPlace K} {X Y : ℝ}

lemma p_eq_of_q_eq (h : v.q = w.q) : v.p = w.p := by
  refine Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.property w.p.property).mp ?_)
  apply v.p.property.dvd_of_dvd_pow (n := w.resDeg)
  rw [← w.q_eq, ← h, v.q_eq]
  exact dvd_pow_self _ v.resDeg_pos.ne'

lemma card_places_of_p_mem {t : Finset Nat.Primes} (h : ∀ v ∈ s, v.p ∈ t) :
    s.card ≤ Module.finrank ℚ K * t.card := by
  refine card_le_mul_card_image_of_maps_to h _ (fun p _ => ?_)
  exact le_trans (card_le_card (fun v hv =>
      (v.mem_placesOver p).mpr (mem_filter.mp hv).2))
    (FinPlace.card_placesOver_le K p)

lemma card_places_of_q_mem {t : Finset ℕ} (h : ∀ v ∈ s, v.q ∈ t) :
    s.card ≤ Module.finrank ℚ K * t.card := by
  refine card_le_mul_card_image_of_maps_to h _ (fun q _ => ?_)
  rcases (s.filter (·.q = q)).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · simp [h]
  have h' : ∀ v ∈ s.filter (·.q = q), v.p ∈ ({w.p} : Finset _) := by
    intro v hv
    exact mem_singleton.mpr (p_eq_of_q_eq
      ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm))
  simpa using card_places_of_p_mem h'

lemma card_places_Ioc (hX : 0 ≤ X) (hY : X ≤ Y)
    (h : ∀ v ∈ s, (v.q : ℝ) ∈ Set.Ioc X Y) :
    (s.card : ℝ) ≤ Module.finrank ℚ K * (Y - X + 1) := by
  have h' : ∀ v ∈ s, v.q ∈ Ioc ⌊X⌋₊ ⌊Y⌋₊ :=
    fun v hv => mem_Ioc.mpr ⟨(Nat.floor_lt hX).mpr (h v hv).1, Nat.le_floor (h v hv).2⟩
  apply le_trans (Nat.cast_le.mpr (card_places_of_q_mem h'))
  rw [Nat.card_Ioc, Nat.cast_mul, Nat.cast_sub (Nat.floor_mono hY)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Nat.floor_le (hX.trans hY), Nat.lt_floor_add_one X]

lemma card_places_of_p_le (hX : 0 ≤ X) (h : ∀ v ∈ s, (v.p.val : ℝ) ≤ X) :
    (s.card : ℝ) ≤ Module.finrank ℚ K * X := by
  have h' : ∀ v ∈ s, v.p ∈ primes.through X :=
    fun v hv => primes.mem_through.mpr (h v hv)
  apply le_trans (Nat.cast_le.mpr (card_places_of_p_mem h'))
  rw [Nat.cast_mul]
  gcongr
  exact card_primes_through hX

lemma card_places_of_q_le (hX : 0 ≤ X) (h : ∀ v ∈ s, (v.q : ℝ) ≤ X) :
    (s.card : ℝ) ≤ Module.finrank ℚ K * X :=
  card_places_of_p_le hX fun v hv => (Nat.cast_le.mpr v.p_le_q).trans (h v hv)

lemma card_ideals_through (K : Type) [Field K] [NumberField K] (hX : 0 ≤ X) :
    (((ideals K).through X).card : ℝ) ≤ Module.finrank ℚ K * X :=
  card_places_of_q_le hX fun _ => (ideals K).mem_through.mp

lemma card_places_higher (h : ∀ v ∈ s, (v.q : ℝ) ≤ X)
    (hs : ∀ v ∈ s, v.q ≠ v.p.val) :
    (s.card : ℝ) ≤ Module.finrank ℚ K * √X := by
  refine card_places_of_p_le (sqrt_nonneg _) fun v hv => le_sqrt_of_sq_le ?_
  rw [← Nat.cast_pow]
  refine le_trans (Nat.cast_le.mpr ?_) (h v hv)
  rw [v.q_eq]
  apply Nat.pow_le_pow_right v.p.property.pos
  refine Nat.lt_of_le_of_ne v.resDeg_pos (Ne.symm fun he => ?_)
  exact hs v hv (v.q_eq.trans (by rw [he, pow_one]))

lemma log_sum_places_le (h : ∀ v ∈ s, (v.q : ℝ) ≤ X) :
    ∑ v ∈ s, log v.q ≤ s.card * log X := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun v hv => Real.log_le_log ((ideals K).pos v) (h v hv)

lemma log_sum_higher (hX : 1 ≤ X) (h : ∀ v ∈ s, (v.q : ℝ) ≤ X)
    (hs : ∀ v ∈ s, v.q ≠ v.p.val) :
    ∑ v ∈ s, log v.q ≤ Module.finrank ℚ K * √X * log X :=
  (log_sum_places_le h).trans (mul_le_mul_of_nonneg_right
    (card_places_higher h hs) (log_nonneg hX))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : FinPlace K → E} {C D : ℝ} {d : E} {r : Rate}

lemma theta_higher (hD : 0 ≤ D) (hX : 1 ≤ X)
    (hf : ∀ v : FinPlace K, v.q = v.p.val → f v = 0)
    (hb : ∀ v : FinPlace K, v.q ≠ v.p.val → ‖f v‖ ≤ D) :
    ‖(ideals K).theta f X‖ ≤ D * (Module.finrank ℚ K * √X * log X) := by
  let s := ((ideals K).through X).filter fun v => v.q ≠ v.p.val
  have he : (ideals K).theta f X = ∑ v ∈ s, log v.q • f v := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro v hv hv'
    have h : v.q = v.p.val := by
      by_contra hn
      exact hv' (mem_filter.mpr ⟨hv, hn⟩)
    rw [hf _ h, smul_zero]
  rw [he]
  have h : ∀ v ∈ s, (v.q : ℝ) ≤ X :=
    fun v hv => (ideals K).mem_through.mp (mem_filter.mp hv).1
  have hs : ∀ v ∈ s, v.q ≠ v.p.val := fun _ hv => (mem_filter.mp hv).2
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_sum_higher hX h hs) hD)
  rw [mul_comm D, sum_mul]
  apply norm_sum_le_of_le
  intro v hv
  have hp : 0 < log v.q := (ideals K).L_pos v
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (hb v (hs v hv)) hp.le

lemma sharp_higher (hD : 0 ≤ D)
    (hf : ∀ v : FinPlace K, v.q = v.p.val → f v = 0)
    (hb : ∀ v : FinPlace K, v.q ≠ v.p.val → ‖f v‖ ≤ D) :
    Sharp (ideals K) f 0 (D * Module.finrank ℚ K) := by
  intro X hX
  rw [smul_zero, sub_zero]
  apply (theta_higher hD hX hf hb).trans
  rw [← mul_assoc, ← mul_assoc]
  gcongr
  nlinarith [log_nonneg hX]

/-- Bounded changes to higher degree places. -/
lemma Sharp.modify_higher (h : Sharp (ideals K) f d C)
    (hD : 0 ≤ D)
    (he : ∀ v : FinPlace K, v.q = v.p.val → g v = f v)
    (hb : ∀ v : FinPlace K, v.q ≠ v.p.val → ‖g v - f v‖ ≤ D) :
    Sharp (ideals K) g d (C + D * Module.finrank ℚ K) := by
  have hs := sharp_higher hD (f := fun v => g v - f v)
    (fun v hv => sub_eq_zero.mpr (he v hv)) hb
  simpa using h.add hs

/-- Bounded changes off a degree-one set. -/
lemma HasPrimeLaw.congr_degreeOne (h : HasPrimeLaw r (ideals K) f d)
    (he : g =ᶠ[degreeOne K] f)
    (hb : ∀ v : FinPlace K, v.q ≠ v.p.val → ‖g v - f v‖ ≤ D) :
    HasPrimeLaw r (ideals K) g d := by
  let k v := if v.q = v.p.val then 0 else g v - f v
  have hk : Sharp (ideals K) k 0 (max D 0 * Module.finrank ℚ K) := by
    refine sharp_higher (le_max_right ..) (fun _ hv => ite_eq_left hv) ?_
    intro v hv
    rw [show k v = g v - f v from ite_eq_right hv]
    exact (hb v hv).trans (le_max_left ..)
  have hadd := h.add (hk.law.of_sharp r)
  rw [add_zero] at hadd
  apply hadd.congr_cofinite
  filter_upwards [eventually_degreeOne_iff.mp he] with v hv
  by_cases hq : v.q = v.p.val
  · simp [k, hq, hv hq]
  · simp [k, hq]

lemma HasPrimeLaw.degree_one (h : HasPrimeLaw r (ideals K) f d)
    (hb : ∀ v, ‖f v‖ ≤ D) :
    HasPrimeLaw r (ideals K) (fun v => if v.q = v.p.val then f v else 0) d := by
  apply h.congr_degreeOne (D := D)
  · exact eventually_degreeOne.mono fun _ hv => ite_eq_left hv
  · intro v hv
    simpa [hv] using hb v

end OAI.NumberTheory.Langlands.PNT
