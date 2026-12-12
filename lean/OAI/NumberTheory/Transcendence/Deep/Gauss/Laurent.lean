module

public import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.PowerSeries.GaussNorm
import OAI.NumberTheory.Transcendence.Deep.Gauss.Overfield

/-!
# Bounded Laurent series and the Gauss norm

* `LaurentBounded`: a formal Laurent series (in particular, finite
  pole order) has coefficients of bounded size.
* `laurentNorm`: Gauss norm (sup). Multiplicative in the
  nonarchimedean case. We prove the lower bound by using the polynomial
  Gauss norm at radii increasing to 1.
* `IsLaurentGauss`: an embedding of the whole Laurent series field
  realizing this norm on all bounded series.
  `Gauss.exists_laurent`: existence, for ground field of characteristic
  zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u

open scoped LaurentSeries Polynomial PowerSeries
open HahnSeries

variable {k : Type u} [Field k]

/-- Bounded coefficients. -/
def LaurentBounded (v : AbsoluteValue k ℝ) (s : k⸨X⸩) : Prop :=
  ∃ R, ∀ i, v (s.coeff i) ≤ R

/-- Sup norm of a bounded series. -/
def laurentNorm (v : AbsoluteValue k ℝ) (s : k⸨X⸩) : ℝ :=
  ⨆ i, v (s.coeff i)

variable {v : AbsoluteValue k ℝ} {s t : k⸨X⸩}

theorem laurentBounded_iff :
    LaurentBounded v s ↔ BddAbove (Set.range fun i ↦ v (s.coeff i)) :=
  by simp [LaurentBounded, BddAbove, upperBounds, Set.Nonempty]

theorem LaurentBounded.le (h : LaurentBounded v s) (i : ℤ) :
    v (s.coeff i) ≤ laurentNorm v s :=
  le_ciSup (laurentBounded_iff.mp h) i

theorem LaurentBounded.nonneg (h : LaurentBounded v s) : 0 ≤ laurentNorm v s :=
  (v.nonneg _).trans (h.le 0)

theorem LaurentBounded.norm_le_iff (h : LaurentBounded v s) {R : ℝ} :
    laurentNorm v s ≤ R ↔ ∀ i, v (s.coeff i) ≤ R :=
  ⟨fun hR i ↦ (h.le i).trans hR, ciSup_le⟩

namespace Gauss

variable (v)

theorem le_single (i j : ℤ) (a : k) :
    v ((single i a).coeff j) ≤ v a := by
  rw [coeff_single]
  split
  · exact le_rfl
  · rw [map_zero]
    exact v.nonneg _

end Gauss

namespace LaurentBounded

variable (v)

theorem single (i : ℤ) (a : k) : LaurentBounded v (HahnSeries.single i a) :=
  ⟨_, fun j ↦ Gauss.le_single v i j a⟩

theorem C (a : k) : LaurentBounded v (HahnSeries.C a) := single v 0 a

theorem algebraMap (a : k) : LaurentBounded v (algebraMap k k⸨X⸩ a) := C v a

theorem zero : LaurentBounded v 0 := by simpa using C v 0

theorem one : LaurentBounded v 1 := C v 1

end LaurentBounded

@[simp] theorem laurentNorm_single (i : ℤ) (a : k) :
    laurentNorm v (single i a) = v a := by
  refine le_antisymm (ciSup_le fun j ↦ Gauss.le_single v i j a) ?_
  simpa using (LaurentBounded.single v i a).le i

@[simp] theorem laurentNorm_zero : laurentNorm v 0 = 0 := by simp [laurentNorm]

theorem LaurentBounded.norm_zero_iff (h : LaurentBounded v s) :
    laurentNorm v s = 0 ↔ s = 0 := by
  constructor
  · intro hz
    ext i
    exact v.eq_zero.mp (le_antisymm ((h.le i).trans_eq hz) (v.nonneg _))
  · rintro rfl; exact laurentNorm_zero

theorem laurentBounded_single_mul_iff (n : ℤ) :
    LaurentBounded v (single n 1 * s) ↔ LaurentBounded v s := by
  simp only [LaurentBounded, coeff_single_mul, one_mul]
  exact exists_congr fun _ ↦
    ⟨fun h i ↦ by simpa only [add_sub_cancel_right] using h (i + n), fun h i ↦ h _⟩

theorem laurentNorm_single_mul (n : ℤ) :
    laurentNorm v (single n 1 * s) = laurentNorm v s := by
  simp only [laurentNorm, coeff_single_mul, one_mul]
  exact (Equiv.subRight n).surjective.iSup_comp (fun i ↦ v (s.coeff i))

theorem coeff_coe_le_iff (f : k⟦X⟧) {R : ℝ} :
    (∀ i : ℤ, v ((f : k⸨X⸩).coeff i) ≤ R) ↔ ∀ n, v (PowerSeries.coeff n f) ≤ R := by
  constructor
  · intro h n
    simpa only [LaurentSeries.coeff_coe_powerSeries] using h n
  · intro h i
    rw [PowerSeries.coeff_coe]
    split
    · rw [map_zero]; exact (v.nonneg _).trans (h 0)
    · exact h _

theorem laurentBounded_coe_iff (f : k⟦X⟧) :
    LaurentBounded v (f : k⸨X⸩) ↔ ∃ R, ∀ n, v (PowerSeries.coeff n f) ≤ R :=
  exists_congr fun _ ↦ coeff_coe_le_iff f

/-- Identification with Mathlib's Gauss norm. -/
theorem LaurentBounded.norm_coe (f : k⟦X⟧) (h : LaurentBounded v (f : k⸨X⸩)) :
    laurentNorm v (f : k⸨X⸩) = PowerSeries.gaussNorm v 1 f := by
  simp only [PowerSeries.gaussNorm_eq, one_pow, mul_one]
  have hb : BddAbove (Set.range fun n ↦ v (PowerSeries.coeff n f)) := by
    obtain ⟨R, hR⟩ := (laurentBounded_coe_iff f).mp h
    exact ⟨R, Set.forall_mem_range.mpr hR⟩
  exact eq_of_forall_ge_iff fun _ ↦ by rw [h.norm_le_iff, ciSup_le_iff hb, coeff_coe_le_iff]

namespace Gauss

theorem abs_sum_le (hv : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → k)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ i ∈ s, v (f i) ≤ R) :
    v (∑ i ∈ s, f i) ≤ R := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

theorem coeff_mul_le (hv : IsNonarchimedean v) {R S : ℝ}
    (h : ∀ i, v (s.coeff i) ≤ R) (g : ∀ i, v (t.coeff i) ≤ S) (i : ℤ) :
    v ((s * t).coeff i) ≤ R * S := by
  have hR := (v.nonneg _).trans (h 0)
  rw [HahnSeries.coeff_mul]
  apply abs_sum_le hv _ _ (mul_nonneg hR ((v.nonneg _).trans (g 0)))
  intro j _
  rw [map_mul]
  exact mul_le_mul (h _) (g _) (v.nonneg _) hR

end Gauss

namespace LaurentBounded

theorem neg (h : LaurentBounded v s) : LaurentBounded v (-s) := by
  simpa [LaurentBounded] using h

theorem add (h : LaurentBounded v s) (g : LaurentBounded v t) :
    LaurentBounded v (s + t) :=
  ⟨laurentNorm v s + laurentNorm v t,
    fun i ↦ by rw [coeff_add]; exact (v.add_le _ _).trans (add_le_add (h.le i) (g.le i))⟩

theorem sub (h : LaurentBounded v s) (g : LaurentBounded v t) :
    LaurentBounded v (s - t) := by rw [sub_eq_add_neg]; exact h.add g.neg

theorem mul (h : LaurentBounded v s) (g : LaurentBounded v t) (hv : IsNonarchimedean v) :
    LaurentBounded v (s * t) :=
  ⟨_, Gauss.coeff_mul_le hv h.le g.le⟩

theorem norm_add (h : LaurentBounded v s) (g : LaurentBounded v t) (hv : IsNonarchimedean v) :
    laurentNorm v (s + t) ≤ max (laurentNorm v s) (laurentNorm v t) := by
  refine ciSup_le fun i ↦ ?_
  rw [coeff_add]
  exact (hv _ _).trans (max_le_max (h.le i) (g.le i))

end LaurentBounded

namespace Gauss

/-! The lower bound for products. Reduce to power series by shifting;
then truncate to polynomials at each radius r < 1. -/

open PowerSeries Filter Topology

variable {f g : k⟦X⟧} {R S T : ℝ}

private theorem trunc_norm_le (hf : ∀ n, v (PowerSeries.coeff n f) ≤ R) (n : ℕ) :
    Polynomial.gaussNorm v 1 (trunc n f) ≤ R := by
  refine (gaussNorm_le_iff v).mpr fun i ↦ ?_
  rw [coeff_trunc]
  split
  · exact hf _
  · rw [map_zero]; exact (v.nonneg _).trans (hf i)

theorem powerSeries_cross (hv : IsNonarchimedean v)
    (hf : ∀ n, v (PowerSeries.coeff n f) ≤ R) (hg : ∀ n, v (PowerSeries.coeff n g) ≤ S)
    (h : ∀ n, v (PowerSeries.coeff n (f * g)) ≤ T) (i j : ℕ) :
    v (PowerSeries.coeff i f) * v (PowerSeries.coeff j g) ≤ T := by
  suffices ∀ r : ℝ, 0 < r → r < 1 →
      v (PowerSeries.coeff i f) * r ^ i * (v (PowerSeries.coeff j g) * r ^ j) ≤ T by
    have idt : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [one_pow, mul_one] using le_of_tendsto
      (((idt.pow i).const_mul _).mul ((idt.pow j).const_mul _))
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).mono (fun r hr ↦ this r hr.1 hr.2))
  intro r hr hr1
  have hT := (v.nonneg _).trans (h 0)
  have hR := (v.nonneg _).trans (hf 0)
  have hRS := mul_nonneg hR ((v.nonneg _).trans (hg 0))
  have ht : Tendsto (fun n : ℕ ↦ max T (R * S * r ^ n)) atTop (𝓝 T) := by
    simpa only [mul_zero, max_eq_left hT] using
      (tendsto_const_nhds (x := T)).max
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (R * S))
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  have hf' := (trunc n f).le_gaussNorm v hr.le i
  have hg' := (trunc n g).le_gaussNorm v hr.le j
  rw [coeff_trunc, ite_eq_left hi] at hf'
  rw [coeff_trunc, ite_eq_left hj] at hg'
  apply le_trans (mul_le_mul hf' hg'
    (mul_nonneg (v.nonneg _) (pow_nonneg hr.le _)) (Polynomial.gaussNorm_nonneg _ _ hr.le))
  rw [← Polynomial.gaussNorm_mul hv hr]
  obtain ⟨d, hd⟩ := (trunc n f * trunc n g).exists_eq_gaussNorm v r
  rw [hd]
  rcases lt_or_ge d n with hlo | hhi
  · apply le_max_of_le_left
    rw [← Polynomial.coeff_coe, Polynomial.coe_mul,
      ← coeff_mul_eq_coeff_trunc_mul_trunc _ _ hlo]
    exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hr.le hr1.le)).trans (h d)
  · apply le_max_of_le_right
    refine mul_le_mul ((gaussNorm_le_iff v).mp ?_ d)
      (pow_le_pow_of_le_one hr.le hr1.le hhi) (pow_nonneg hr.le _) hRS
    rw [Polynomial.gaussNorm_mul hv zero_lt_one]
    exact mul_le_mul (trunc_norm_le hf _) (trunc_norm_le hg _)
      (Polynomial.gaussNorm_nonneg _ _ zero_le_one) hR

private theorem le_mul_coe (hv : IsNonarchimedean v)
    (hf : LaurentBounded v (f : k⸨X⸩)) (hg : LaurentBounded v (g : k⸨X⸩)) :
    laurentNorm v (f : k⸨X⸩) * laurentNorm v (g : k⸨X⸩) ≤
      laurentNorm v ((f : k⸨X⸩) * (g : k⸨X⸩)) := by
  have h := (hf.mul hg hv).le
  rw [← PowerSeries.coe_mul] at h ⊢
  have hfg := (coeff_coe_le_iff _).mp h
  have hf' := (coeff_coe_le_iff _).mp hf.le
  have hg' := (coeff_coe_le_iff _).mp hg.le
  rw [hg.norm_coe, PowerSeries.gaussNorm_eq]
  simp only [one_pow, mul_one]
  rw [Real.mul_iSup_of_nonneg hf.nonneg]
  refine ciSup_le fun j ↦ ?_
  rw [hf.norm_coe, PowerSeries.gaussNorm_eq]
  simp only [one_pow, mul_one]
  rw [Real.iSup_mul_of_nonneg (v.nonneg _)]
  exact ciSup_le fun i ↦ powerSeries_cross hv hf' hg' hfg i j

end Gauss

theorem LaurentBounded.norm_mul (h : LaurentBounded v s) (g : LaurentBounded v t)
    (hv : IsNonarchimedean v) :
    laurentNorm v (s * t) = laurentNorm v s * laurentNorm v t := by
  refine le_antisymm (ciSup_le (Gauss.coeff_mul_le hv h.le g.le)) ?_
  obtain ⟨a, ha⟩ := (LaurentSeries.hasOrder_order s).exists_single_mul_eq
  obtain ⟨b, hb⟩ := (LaurentSeries.hasOrder_order t).exists_single_mul_eq
  rw [← ha, laurentBounded_single_mul_iff] at h
  rw [← hb, laurentBounded_single_mul_iff] at g
  rw [← ha, ← hb, laurentNorm_single_mul, laurentNorm_single_mul,
    mul_mul_mul_comm, single_mul_single, mul_one, laurentNorm_single_mul]
  exact Gauss.le_mul_coe hv h g

namespace Gauss

variable (v) (hv : IsNonarchimedean v)

/-- Bounded Laurent series as a subalgebra. -/
def boundedLaurent : Subalgebra k k⸨X⸩ where
  carrier := {s | LaurentBounded v s}
  algebraMap_mem' := LaurentBounded.algebraMap v
  add_mem' := LaurentBounded.add
  mul_mem' h g := LaurentBounded.mul h g hv

theorem mem_boundedLaurent : s ∈ boundedLaurent v hv ↔ LaurentBounded v s := Iff.rfl

/-- Sup norm is an absolute value on bounded Laurent series. -/
def boundedAbs : AbsoluteValue (boundedLaurent v hv) ℝ where
  toFun s := laurentNorm v s
  map_mul' s t := LaurentBounded.norm_mul s.prop t.prop hv
  nonneg' s := LaurentBounded.nonneg s.prop
  eq_zero' s := (LaurentBounded.norm_zero_iff s.prop).trans
    (show (s : k⸨X⸩) = 0 ↔ s = 0 by simp)
  add_le' s t := (LaurentBounded.norm_add s.prop t.prop hv).trans
    (max_le_add_of_nonneg (LaurentBounded.nonneg s.prop) (LaurentBounded.nonneg t.prop))

theorem boundedAbs_nonarch : IsNonarchimedean (boundedAbs v hv) :=
  fun s t ↦ LaurentBounded.norm_add s.prop t.prop hv

end Gauss

variable {Ω : Type*} [NormedField Ω]

/-- An embedding of the Laurent series field satisfying the Gauss
property on **all bounded** series. -/
def IsLaurentGauss (v : AbsoluteValue k ℝ) (σ : k⸨X⸩ →+* Ω) : Prop :=
  ∀ ⦃s⦄, LaurentBounded v s → ‖σ s‖ = laurentNorm v s

theorem Gauss.exists_laurent [CharZero k] (v : AbsoluteValue k ℝ)
    (hv : IsNonarchimedean v) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (σ : k⸨X⸩ →+* Ω),
      IsLaurentGauss v σ := by
  obtain ⟨w, hw, he⟩ := Gauss.exists_abs_extension (Gauss.boundedLaurent v hv).val.toRingHom
    Subtype.val_injective _ (Gauss.boundedAbs_nonarch v hv)
  obtain ⟨Ω, n, u, c, a, σ, hσ⟩ := Gauss.exists_algClosed w hw
  exact ⟨Ω, n, u, c, a, σ, fun s hs ↦ (hσ s).trans (he ⟨s, hs⟩)⟩

theorem Gauss.laurent_X :
    algebraMap k[X] k⸨X⸩ Polynomial.X = single 1 1 := by
  change ofPowerSeries ℤ k ((Polynomial.X : k[X]) : k⟦X⟧) = _
  rw [Polynomial.coe_X, PowerSeries.coe_X]

theorem Gauss.map_laurent_poly {R : Type*} [CommSemiring R]
    (σ : k⸨X⸩ →+* R) (p : k[X]) :
    σ (algebraMap k[X] k⸨X⸩ p) =
      p.eval₂ (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  suffices σ.comp (algebraMap k[X] k⸨X⸩) =
    Polynomial.eval₂RingHom (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1))
    from DFunLike.congr_fun this p
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp
  · rw [RingHom.comp_apply, Gauss.laurent_X]
    simp

theorem laurentBounded_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    LaurentBounded v (algebraMap k[X] k⸨X⸩ p) := by
  refine (laurentBounded_coe_iff (p : k⟦X⟧)).mpr ⟨p.gaussNorm v 1, fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _

theorem laurentNorm_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    laurentNorm v (algebraMap k[X] k⸨X⸩ p) = p.gaussNorm v 1 :=
  (LaurentBounded.norm_coe (p : k⟦X⟧) (laurentBounded_poly v p)).trans
    (p.gaussNorm_coe_powerSeries v zero_le_one)

namespace IsLaurentGauss

variable {σ : k⸨X⸩ →+* Ω} (h : IsLaurentGauss v σ)
include h

theorem norm_le_iff (hs : LaurentBounded v s) {R : ℝ} :
    ‖σ s‖ ≤ R ↔ ∀ i, v (s.coeff i) ≤ R := by rw [h hs, hs.norm_le_iff]

theorem norm_le {R : ℝ} (hs : ∀ i, v (s.coeff i) ≤ R) : ‖σ s‖ ≤ R :=
  (h.norm_le_iff ⟨_, hs⟩).mpr hs

theorem coeff_le (hs : LaurentBounded v s) (i : ℤ) : v (s.coeff i) ≤ ‖σ s‖ :=
  (h.norm_le_iff hs).mp le_rfl i

theorem norm_coe_le_iff (f : k⟦X⟧) (hf : ∃ R, ∀ n, v (PowerSeries.coeff n f) ≤ R) {R : ℝ} :
    ‖σ (f : k⸨X⸩)‖ ≤ R ↔ ∀ n, v (PowerSeries.coeff n f) ≤ R := by
  rw [h.norm_le_iff ((laurentBounded_coe_iff f).mpr hf), coeff_coe_le_iff]

theorem norm_single (i : ℤ) (a : k) : ‖σ (single i a)‖ = v a := by
  rw [h (LaurentBounded.single _ _ _), laurentNorm_single]

theorem norm_C (a : k) : ‖σ (C a)‖ = v a := h.norm_single 0 a
theorem norm_algebraMap (a : k) : ‖σ (algebraMap k k⸨X⸩ a)‖ = v a := h.norm_C a

theorem norm_poly (p : k[X]) :
    ‖σ (algebraMap k[X] k⸨X⸩ p)‖ = p.gaussNorm v 1 := by
  rw [h (laurentBounded_poly _ _), laurentNorm_poly]

theorem isGauss : IsGauss (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  refine ⟨by rw [h.norm_single, map_one], fun f i ↦ ?_⟩
  rw [RingHom.comp_apply, h.norm_algebraMap, ← Gauss.map_laurent_poly, h.norm_poly]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _

theorem map {Ω' : Type*} [NormedField Ω'] (φ : Ω →+* Ω')
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) : IsLaurentGauss v (φ.comp σ) :=
  fun _ hs ↦ (hφ _).trans (h hs)

end IsLaurentGauss

section Change

variable {k' : Type*} [Field k'] {w : AbsoluteValue k' ℝ}
variable (φ : k⸨X⸩ →+* k'⸨X⸩)
variable (he : ∀ (s : k⸨X⸩) (R : ℝ),
  (∀ i, w ((φ s).coeff i) ≤ R) ↔ ∀ i, v (s.coeff i) ≤ R)

include he in
theorem laurentBounded_map_iff :
    LaurentBounded w (φ s) ↔ LaurentBounded v s :=
  exists_congr (he s)

include he in
theorem IsLaurentGauss.comp {σ : k'⸨X⸩ →+* Ω} (h : IsLaurentGauss w σ) :
    IsLaurentGauss v (σ.comp φ) :=
  fun s hs ↦ eq_of_forall_ge_iff fun _ ↦ by
    rw [RingHom.comp_apply, h.norm_le_iff ((laurentBounded_map_iff φ he).mpr hs), he,
      hs.norm_le_iff]

open LaurentSeries

theorem IsLaurentGauss.restrict {σ : k'⸨X⸩ →+* Ω} (h : IsLaurentGauss w σ)
    (j : k →+* k') (hj : ∀ a, w (j a) = v a) :
    IsLaurentGauss v (σ.comp (mapHom j)) :=
  h.comp _ (fun s R ↦ by simp only [coeff_mapHom, hj])

theorem laurentBounded_mapHom_iff (j : k →+* k') (hj : ∀ a, w (j a) = v a) :
    LaurentBounded w (mapHom j s) ↔ LaurentBounded v s := by
  simp only [LaurentBounded, coeff_mapHom, hj]

theorem Gauss.expand_le_iff (e : ℕ+) (s : k⸨X⸩) (R : ℝ) :
    (∀ i, v ((expand e s).coeff i) ≤ R) ↔ ∀ i, v (s.coeff i) ≤ R := by
  constructor
  · intro h i
    simpa using h (e * i)
  · intro h i
    rw [coeff_expand]
    split
    · exact h _
    · rw [map_zero]; exact (v.nonneg _).trans (h 0)

theorem laurentBounded_expand_iff (e : ℕ+) :
    LaurentBounded v (expand e s) ↔ LaurentBounded v s :=
  exists_congr (Gauss.expand_le_iff e s)

variable {σ : k⸨X⸩ →+* Ω}

theorem IsLaurentGauss.expand (h : IsLaurentGauss v σ) (e : ℕ+) :
    IsLaurentGauss v (σ.comp (expand e).toRingHom) :=
  h.comp _ (Gauss.expand_le_iff e)

theorem Gauss.coeff_rescale_le (u : kˣ) (hu : v u ≤ 1) {n : ℤ} (hn : HasOrder s n)
    {R : ℝ} (h : ∀ i, v (s.coeff i) ≤ R) (i : ℤ) :
    v ((rescale u s).coeff i) ≤ v u ^ n * R := by
  rw [coeff_rescale, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀]
  have hp : 0 < v u := v.pos u.ne_zero
  rcases lt_or_ge i n with hi | hi
  · rw [hn.coeff_eq_zero hi, map_zero, mul_zero]
    exact mul_nonneg (zpow_nonneg hp.le _) ((v.nonneg _).trans (h 0))
  · exact mul_le_mul (zpow_le_zpow_right_of_le_one₀ hp hu hi) (h i)
      (v.nonneg _) (zpow_nonneg hp.le _)

theorem LaurentBounded.rescale (h : LaurentBounded v s) (u : kˣ) (hu : v u ≤ 1) :
    LaurentBounded v (rescale u s) :=
  ⟨_, Gauss.coeff_rescale_le u hu (hasOrder_order s) h.le⟩

theorem IsLaurentGauss.rescale (h : IsLaurentGauss v σ) (u : kˣ) (hu : v u = 1) :
    IsLaurentGauss v (σ.comp (rescale u).toRingHom) := by
  apply h.comp
  intro s R
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_rescale,
    map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hu, one_zpow, one_mul]

end Change

end OAI.NumberTheory.Transcendence
