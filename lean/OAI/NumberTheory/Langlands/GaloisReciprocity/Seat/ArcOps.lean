module

public import OAI.NumberTheory.Langlands.Arc
import OAI.NumberTheory.Langlands.PrimeBasic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Arc operations

Individual evaluations, displacements and apertures.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open Analysis.Langlands Langlands
open Langlands.ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky} (S : Seat R K)
    (p : Nat.Primes) (j : ℤ) (e : S.P.Eval p)
    {F G F' G' : Profile K.G}

theorem continuous_hop : Continuous (S.hop p j e) := by
  unfold hop
  exact continuous_id'.mul continuous_const

theorem measurePreserving_hop : MeasurePreserving (S.hop p j e) K.κ K.κ :=
  measurePreserving_mul_right _ _

theorem ae_hop {P : K.Z → Prop} (h : ∀ᵐ z ∂K.κ, P z) :
    ∀ᵐ z ∂K.κ, P (S.hop p j e z) :=
  (S.measurePreserving_hop p j e).quasiMeasurePreserving.ae h

@[simp] theorem hop_time (z : K.Z) :
    (S.hop p j e z).1.toAdd = z.1.toAdd + j * logPrime p := by
  simp [hop, PrimeMotion.alpha]

theorem hop_add (k : ℤ) (z : K.Z) :
    S.hop p (j+k) e z = S.hop p k e (S.hop p j e z) := by
  rw [hop, hop, hop, zpow_add, mul_assoc]

@[simp] theorem hop_zero (z : K.Z) : S.hop p 0 e z = z := by
  simp [hop]

@[simp] theorem hop_neg_hop (z : K.Z) :
    S.hop p (-j) e (S.hop p j e z) = z := by
  rw [← hop_add, add_neg_cancel, hop_zero]

@[simp] theorem hop_hop_neg (z : K.Z) :
    S.hop p j e (S.hop p (-j) e z) = z := by
  rw [← hop_add, neg_add_cancel, hop_zero]

theorem rate_pos (t : ℝ) : 0 < rate p j t :=
  mul_pos (logPrime_pos p) (Real.exp_pos _)

@[fun_prop] theorem continuous_rate : Continuous (rate p j) := by
  unfold rate
  fun_prop

theorem rate_flip (t : ℝ) :
    rate p (-j) (t + j * logPrime p) = rate p j t := by
  unfold rate
  rw [Int.cast_neg, neg_mul, add_neg_cancel_right, min_comm]

theorem contact_flip (F G : Profile K.G) :
    S.contact p (-j) e F G = S.contact p j e G F := by
  unfold contact
  rw [← integral_mul_right_eq_self _ (S.m.alpha p e ^ j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change rate _ _ (S.hop p j e z).1.toAdd * F (S.hop p j e z) *
    G (S.hop p (-j) e (S.hop p j e z)) = _
  rw [hop_time, rate_flip, hop_neg_hop, mul_right_comm]

theorem signal_rate (F : Profile K.G) :
    IsSignal (fun z ↦ rate p j z.1.toAdd * F z) :=
  F.isSignal.continuous_mul (by fun_prop)

theorem integrable_contact (F G : Profile K.G) :
    Integrable (fun z ↦ rate p j z.1.toAdd * F z * G (S.hop p j e z)) K.κ := by
  exact ((signal_rate p j F).mul
    (G.isSignal.comp_homeomorph (Homeomorph.mulRight _))).integrable

theorem contact_nonneg (F G : Profile K.G) : 0 ≤ S.contact p j e F G :=
  integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (rate_pos ..).le (F.nonneg _)) (G.nonneg _)

theorem contact_mono (hf : F.toFun ≤ᵐ[K.κ] F') (hg : G.toFun ≤ᵐ[K.κ] G') :
    S.contact p j e F G ≤ S.contact p j e F' G' := by
  refine integral_mono_ae (integrable_contact ..) (integrable_contact ..) ?_
  filter_upwards [hf, S.ae_hop p j e hg] with z h k
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (rate_pos ..).le)
    k (G.nonneg _) (mul_nonneg (rate_pos ..).le (F'.nonneg _))

theorem contact_congr (hf : F.toFun =ᵐ[K.κ] F') (hg : G.toFun =ᵐ[K.κ] G') :
    S.contact p j e F G = S.contact p j e F' G' :=
  le_antisymm (contact_mono _ _ _ _ hf.le hg.le) (contact_mono _ _ _ _ hf.ge hg.ge)

theorem contact_zero
    (h : ∀ᵐ z ∂K.κ, F z = 0 ∨ G (S.hop p j e z) = 0) :
    S.contact p j e F G = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with z hz
  rcases hz with hz | hz <;> simp [hz]

theorem contact_add_left (F F' G : Profile K.G) :
    S.contact p j e (F + F') G = S.contact p j e F G + S.contact p j e F' G := by
  unfold contact
  simp_rw [Profile.add_apply, mul_add, add_mul]
  exact integral_add (integrable_contact ..) (integrable_contact ..)

theorem contact_add_right (F G G' : Profile K.G) :
    S.contact p j e F (G + G') = S.contact p j e F G + S.contact p j e F G' := by
  rw [← contact_flip, contact_add_left, contact_flip, contact_flip]

variable {S p j e}

private theorem nz {z} (le : F z ≤ G z) (h : F z ≠ 0) : G z ≠ 0 :=
  (lt_of_lt_of_le (lt_of_le_of_ne (F.nonneg _) (Ne.symm h)) le).ne'

theorem InBand.mono {lo hi} (h : InBand K G lo hi) (le : F.toFun ≤ᵐ[K.κ] G) :
    InBand K F lo hi := by
  change ∀ᵐ z ∂K.κ, G z ≠ 0 → _ at h
  exact (h.and le).mono fun _ hz hn ↦ hz.1 (nz hz.2 hn)

theorem Arc.mono (h : Arc K p G) (le : F.toFun ≤ᵐ[K.κ] G) : Arc K p F := by
  obtain ⟨_, _, l, h⟩ := h
  exact ⟨_, _, l, h.mono le⟩

theorem Twin.mono (h : Twin K p j F G)
    (hf : F'.toFun ≤ᵐ[K.κ] F) (hg : G'.toFun ≤ᵐ[K.κ] G) :
    Twin K p j F' G' := by
  obtain ⟨n, _, _, l, f, g⟩ := h
  exact ⟨n, _, _, l, f.mono hf, g.mono hg⟩

theorem Twin.flip (h : Twin K p j F G) : Twin K p (-j) G F := by
  obtain ⟨n, lo, hi, l, f, g⟩ := h
  refine ⟨neg_ne_zero.mpr n, _, _, ?_, g, ?_⟩
  · rwa [add_sub_add_right_eq_sub]
  · simpa using f

theorem Twin.left_arc (h : Twin K p j F G) : Arc K p F := by
  obtain ⟨_, lo, hi, l, f, _⟩ := h
  exact ⟨_, _, l, f⟩

theorem Twin.right_arc (h : Twin K p j F G) : Arc K p G := h.flip.left_arc

theorem index_unique {i j : ℤ} {lo hi t : ℝ} (l : hi - lo < logPrime p)
    (h : t ∈ Set.Icc lo hi)
    (k : t + i * logPrime p ∈ Set.Icc (lo + j * logPrime p) (hi + j * logPrime p)) :
    i = j := by
  rcases lt_trichotomy i j with n | n | n
  · have u : (i : ℝ) + 1 ≤ j := by exact_mod_cast n
    linarith [mul_le_mul_of_nonneg_right u (logPrime_pos p).le, h.2, k.1]
  · exact n
  · have u : (j : ℝ) + 1 ≤ i := by exact_mod_cast n
    linarith [mul_le_mul_of_nonneg_right u (logPrime_pos p).le, h.1, k.2]

theorem Twin.apart (h : Twin K p j F G) :
    ∀ᵐ z ∂K.κ, F z = 0 ∨ G z = 0 := by
  obtain ⟨n, lo, hi, l, f, g⟩ := h
  change ∀ᵐ z ∂K.κ, F z ≠ 0 → _ at f
  change ∀ᵐ z ∂K.κ, G z ≠ 0 → _ at g
  filter_upwards [f, g] with z hz kz
  by_contra! q
  exact n (index_unique (i := 0) l (hz q.1) (by simpa using kz q.2)).symm

theorem Twin.off (h : Twin K p j F G) {i} (hne : i ≠ j) :
    ∀ᵐ z ∂K.κ, F z = 0 ∨ G (S.hop p i e z) = 0 := by
  obtain ⟨_, lo, hi, l, f, g⟩ := h
  change ∀ᵐ z ∂K.κ, F z ≠ 0 → _ at f
  change ∀ᵐ z ∂K.κ, G z ≠ 0 → _ at g
  filter_upwards [f, S.ae_hop p i e g] with z hz kz
  rw [hop_time] at kz
  by_contra! q
  exact hne (index_unique l (hz q.1) (kz q.2))

theorem off_contact (h : Twin K p j F G) {i} (hne : i ≠ j) :
    S.contact p i e F G = 0 := contact_zero _ _ _ _ (h.off hne)

theorem tsum_contact (h : Twin K p j F G) :
    ∑' i, S.contact p i e F G = S.contact p j e F G :=
  tsum_eq_single j (fun _ hn ↦ off_contact h hn)

variable {d d' : ℝ}

theorem Tall.mono (h : S.Tall p j e F G d)
    (hf : F'.toFun ≤ᵐ[K.κ] F) (hg : G'.toFun ≤ᵐ[K.κ] G) (le : d ≤ d') :
    S.Tall p j e F' G' d' := by
  unfold Tall at *
  filter_upwards [h, hf, S.ae_hop p j e hg] with z hz f g x y
  exact (mul_le_mul_of_nonneg_right (add_le_add f g) (rate_pos ..).le).trans
    ((hz (nz f x) (nz g y)).trans le)

theorem Tall.mono' (h : S.Tall p j e F G d) (le : d ≤ d') :
    S.Tall p j e F G d' := h.mono .rfl .rfl le

theorem Tall.flip (h : S.Tall p j e F G d) : S.Tall p (-j) e G F d := by
  unfold Tall at *
  filter_upwards [S.ae_hop p (-j) e h] with z hz x y
  rw [hop_hop_neg, hop_time] at hz
  have t := rate_flip p (-j) z.1.toAdd
  rw [neg_neg] at t
  rw [← t, add_comm (G z)]
  exact hz y x

/-- A common duration suffices for all evaluations. -/
theorem eventually_tall (S : Seat R K) (p j) (F G : Profile K.G) :
    ∀ᶠ d in Filter.atTop, ∀ e, S.Tall p j e F G d := by
  obtain ⟨a, ha⟩ := (signal_rate p j F).bdd
  obtain ⟨b, hb⟩ := (signal_rate p (-j) G).bdd
  filter_upwards [Filter.eventually_ge_atTop (a+b)] with d hd e
  refine Filter.Eventually.of_forall fun z _ _ ↦ ?_
  rw [mul_comm, mul_add]
  have k := hb (S.hop p j e z)
  rw [hop_time, rate_flip] at k
  exact (add_le_add ((le_abs_self _).trans (ha z)) ((le_abs_self _).trans k)).trans hd

theorem Cross.mono (h : S.Cross p j e F G d)
    (hf : F'.toFun ≤ᵐ[K.κ] F) (hg : G.toFun ≤ᵐ[K.κ] G') (le : d' ≤ d) :
    S.Cross p j e F' G' d' := by
  unfold Cross at *
  filter_upwards [h, hf, S.ae_hop p j e hg] with z hz f g x
  exact (le.trans (hz (nz f x))).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub g f) (rate_pos ..).le)

theorem Cross.mono' (h : S.Cross p j e F G d) (le : d' ≤ d) :
    S.Cross p j e F G d' := h.mono .rfl .rfl le

variable {M : S.Mask p}

theorem Orbital.measurable (h : S.Orbital p M) (e) : MeasurableSet (M e) := by
  induction h with
  | shadow hs _ _ _ _ =>
    unfold Seat.shadow
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j ↦ hs.preimage (S.continuous_hop p j e).measurable
  | compl _ ih => exact ih.compl
  | inter _ _ ih ik => exact ih.inter ik

theorem Orbital.hop_iff (h : S.Orbital p M) (j : ℤ) (e z) :
    S.hop p j e z ∈ M e ↔ z ∈ M e := by
  induction h with
  | shadow =>
    constructor
    · rintro ⟨i, h⟩
      exact ⟨j+i, by rwa [hop_add]⟩
    · rintro ⟨i, h⟩
      exact ⟨-j+i, by rwa [hop_add, hop_neg_hop]⟩
  | compl _ ih => exact not_congr ih
  | inter _ _ ih ik => exact and_congr ih ik

/-- A fixed location mask on one arc is realizable by an orbital mask. -/
theorem arc_orbital (S : Seat R K) (ha : Arc K p F)
    (hm : ∀ᵐ z ∂K.κ, G z ≠ 0 → G z = F z) :
    ∃ (M : S.Mask p) (h : S.Orbital p M), ∀ e,
      (F.restrict (h.measurable e)).toFun =ᵐ[K.κ] G := by
  obtain ⟨lo, hi, l, f⟩ := ha
  change ∀ᵐ z ∂K.κ, F z ≠ 0 → _ at f
  let s : Set K.Z := {z | G z ≠ 0 ∧ z.1.toAdd ∈ Set.Icc lo hi}
  have hs : MeasurableSet s :=
    (measurableSet_eq_fun G.measurable measurable_const).compl.inter
      (measurableSet_Icc.preimage continuous_fst.toAdd.measurable)
  refine ⟨_, .shadow hs lo hi l (fun z h ↦ h.2), fun e ↦ ?_⟩
  rw [Profile.coe_restrict]
  filter_upwards [f, hm] with z hz kz
  by_cases m : z ∈ S.shadow p s e
  · rw [Set.indicator_of_mem m]
    by_cases n : F z = 0
    · grind
    obtain ⟨j, k, k'⟩ := m
    rw [hop_time] at k'
    have hj : j = 0 := index_unique l (hz n) (by simpa using k')
    rw [hj, hop_zero] at k
    exact (kz k).symm
  · rw [Set.indicator_of_notMem m]
    symm
    by_contra h
    have n : F z ≠ 0 := kz h ▸ h
    exact m ⟨0, by rw [hop_zero]; exact ⟨h, hz n⟩⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
