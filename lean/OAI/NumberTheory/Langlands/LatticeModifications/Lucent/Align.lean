module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Spectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Domain
public import OAI.NumberTheory.Langlands.LatticeModifications.FlareGlass.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Stereo
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
Produce a spectrum from tangent queries with affine relative ranks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal MeasureTheory
open scoped ENNReal

universe u
variable {ι : Type} {C : Ac.{u}} [Abel C] [EMeasured C] {X : C} {a : Shutter X}

def Behind (z : ι → ℝ) (b : ℝ) (u : ι → ℝ) (h : ℝ) (v : ι → ℝ) (k : ℝ) :=
  h < k ∧ ∀ i, b * (v i - u i) < (k-h) * z i

lemma behind_eventually [Fintype ι] {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    (b : ℝ) (u v : ι → ℝ) (h : ℝ) :
    ∀ᶠ k in atTop, Behind z b u h v k ∧ Behind z b u (-k) v h := by
  rw [eventually_and]
  constructor
  · refine (eventually_gt_atTop h).and (eventually_all.mpr fun i => ?_)
    filter_upwards [eventually_gt_atTop (b*(v i-u i)/z i + h)] with k hk
    exact (div_lt_iff₀ (hz i)).mp (lt_sub_iff_add_lt.mpr hk)
  · apply Eventually.and
    · filter_upwards [eventually_gt_atTop (-h)] with k hk ; linarith
    · apply eventually_all.mpr
      intro i
      filter_upwards [eventually_gt_atTop (b*(v i-u i)/z i - h)] with k hk
      exact (div_lt_iff₀ (hz i)).mp (by linarith)

abbrev Directional (ι : Type) := ((ι → ℝ) × ℝ) →ₗ[ℝ] ℝ

structure Align (a : Shutter X) (z : ι → ℝ) (b : ℝ)
    (V : (ι → ℝ) → ℝ → Sb X) (L : Directional ι) : Prop where
  depth : ∀ i, 0 < z i
  height : 0 < b
  compare {u h v k} : Behind z b u h v k →
    V u h ≤ V v k ∧ L (u,h) ≤ L (v,k) ∧
    (elen C).eGap (V v k) (V u h) = ENNReal.ofReal (L (v,k) - L (u,h))
  lower (u h) {t} : 0 ≤ t → (a.op t).push (V u h) = V u (h-t)
  chord (u h v k) {r s : ℝ} : 0 ≤ r → 0 ≤ s → r+s = 1 →
    V (r • u + s • v) (r*h + s*k) ≤ V u h ⊔ V v k

namespace Align
variable {z : ι → ℝ} {b : ℝ} {V : (ι → ℝ) → ℝ → Sb X} {L : Directional ι}
  (p : Align a z b V L)
include p

lemma same {h k : ℝ} (u : ι → ℝ) (lt : h < k) : Behind z b u h u k :=
  ⟨lt, fun i => by rw [sub_self, mul_zero]; exact mul_pos (sub_pos.mpr lt) (p.depth i)⟩

def flash : FlareGlass a where
  mass := L (0,1)
  nonneg := (show 0 = L (0,0) from (map_zero L).symm).trans_le
    (p.compare (p.same 0 zero_lt_one)).2.1
  step := V 0
  push ht s := p.lower _ s ht
  increment := by
    intro s t le
    rcases le.eq_or_lt with rfl|lt
    · simp
    rw [(p.compare (p.same 0 lt)).2.2, ← map_sub,
      show ((0,t) : (ι → ℝ) × ℝ) - (0,s) = (t-s) • (0,1) by ext <;> simp,
      map_smul, smul_eq_mul, mul_comm]

variable [Fintype ι]

def cut (u : ι → ℝ) (h : ℝ) : p.flash.Cut where
  val := V u h
  lb := by
    obtain ⟨k,_,lt⟩ := (behind_eventually p.depth b 0 u h).exists
    exact ⟨_, (p.compare lt).1⟩
  ub := by
    obtain ⟨k,lt,_⟩ := (behind_eventually p.depth b u 0 h).exists
    exact ⟨_, (p.compare lt).1⟩

lemma diff {u v : ι → ℝ} {h k : ℝ} (lt : Behind z b u h v k) :
    rk (p.cut v k) - rk (p.cut u h) = L (v,k) - L (u,h) := by
  have le : p.cut u h ≤ p.cut v k := (p.compare lt).1
  have e := FlareGlass.Cut.gap_eq (p.cut v k) (p.cut u h)
  change gap _ _ = ((elen C).eGap (V v k) (V u h)).toReal at e
  rwa [gap_eq, sup_eq_left.mpr le, (p.compare lt).2.2,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (p.compare lt).2.1)] at e

lemma rk_cut (u : ι → ℝ) (h : ℝ) : rk (p.cut u h) = L (u,h) := by
  obtain ⟨k,⟨lt,-⟩,hk⟩ := ((behind_eventually p.depth b u 0 h).and (eventually_gt_atTop 0)).exists
  have : rk (p.cut 0 0) = L (0,0) := by
    change rk (p.flash.atCut 0) = L 0
    rw [p.flash.rk_at, mul_zero, map_zero]
  linarith [p.diff lt, p.diff (p.same 0 hk)]

lemma roll (u : ι → ℝ) (t : ℝ) : shift (p.cut u 0) t = p.cut u t := by
  apply (FlareGlass.down_inj (le_max_right t 0)).mp
  rw [show shift _ _ = FlareGlass.lift _ _ from rfl,
    FlareGlass.down_lift (le_max_right t 0) (le_max_left ..)]
  apply FlareGlass.Cut.ext
  change (a.op _).push (V u _) = (a.op _).push (V u _)
  rw [p.lower _ _ (sub_nonneg.mpr (le_max_left ..)), p.lower _ _ (le_max_right ..), zero_sub, neg_sub]

lemma planar : Planar (fun u => p.cut u 0) where
  bounded _ := FlareGlass.isScalarBound ..
  chord := by
    intro u v t ht ht' s
    rw [p.roll, p.roll]
    have e := p.chord u (t*s) v (t*s-s) (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
    rw [show (1-t) * (t*s) + t*(t*s-s) = 0 by ring] at e
    exact e
  rank := by
    intro u v t _ _
    rw [p.rk_cut, p.rk_cut, p.rk_cut,
      show ((1-t) • u + t • v,0) = (1-t) • (u,(0:ℝ)) + t • (v,0) by ext <;> simp,
      map_add, map_smul, map_smul]
    rfl

section
variable [ELengthComplete C] [StereoAPI.{0,u}]

theorem spectrum_exists : ∃ S : Spectrum a ι, S.plane = V := by
  classical
  obtain ⟨s⟩ := StereoAPI.available p.planar
  refine ⟨{
    μ := s.μ
    finite := s.finite
    Reads := fun f x => ∃ c, s.Reads f c ∧ c.val = x
    integrable := by rintro _ _ ⟨_,h,-⟩; exact h.integrable
    plane := V
    mask := fun r => (s.cell r 1 0).val
    read_plane := ?_
    read_mask := ?_
    lower := ?_
    sup := by
      rintro _ _ _ _ ⟨_,h,rfl⟩ ⟨_,g,rfl⟩
      exact ⟨_, h.sup g, rfl⟩
    inf := by
      rintro _ _ _ _ ⟨_,h,rfl⟩ ⟨_,g,rfl⟩
      exact ⟨_, h.inf g, rfl⟩
    eGap := ?_
  },rfl⟩
  · intro y h
    refine ⟨p.cut y h, ?_, rfl⟩
    simpa only [p.roll, ← neg_add_eq_sub] using (Stereo.Reads.base (s.plane y)).roll h
  · intro r hr
    exact ⟨_, s.read_cell hr 1 0, rfl⟩
  · rintro f _ t ⟨c,h,rfl⟩ ht
    exact ⟨_, h.roll (-t), by rw [FlareGlass.shift_nonpos (neg_nonpos.mpr ht), neg_neg]⟩
  · rintro f g _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    rw [← FlareGlass.Cut.ofReal_gap, gap_eq, (h.sup k).rk_eq, k.rk_eq, add_sub_add_left_eq_sub,
      ← integral_sub (h.sup k).integrable k.integrable]
    simp only [Pi.sup_apply, sup_sub, sub_self]
end

variable (S : Spectrum a ι) (hs : S.plane = V)
include hs

lemma mass : S.μ.real univ = L (0,1) := by
  have e := S.eGap_layer 1 0
  rw [sub_zero, mul_one, hs, (p.compare (p.same _ zero_lt_one)).2.2,
    show L (0,0) = 0 from map_zero L, sub_zero] at e
  exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg p.flash.nonneg).mp e.symm

lemma ball {u : ι → ℝ} {h} (hh : 0 ≤ h) (he : ∀ i, b * u i ≤ h * z i) :
    ∀ᵐ x ∂S.μ, u ⬝ᵥ x ≤ h := by
  obtain ⟨k,-,hk,tk⟩ := exists_seq_strictAnti_tendsto h
  have claim (n) : V 0 0 ≤ V u (k n) := by
    refine (p.compare ⟨hh.trans_lt (hk n), fun i => ?_⟩).1
    simpa using (he i).trans_lt (mul_lt_mul_of_pos_right (hk n) (p.depth i))
  rw [← hs] at claim
  have f (n) := (S.le_iff (S.read_const _) (S.read_plane _ _)).mp (claim n)
  filter_upwards [ae_all_iff.mpr f] with x fx
  exact ge_of_tendsto' tk (fun n => sub_nonneg.mp (fx n))

lemma supp : ∀ᵐ x ∂S.μ, x ∈ domain z b := by
  classical
  have h (i) : ∀ᵐ x ∂S.μ, 0 ≤ x i := by
    suffices ∀ᵐ x ∂S.μ, Pi.single i (-1) ⬝ᵥ x ≤ 0 by simpa using this
    refine p.ball S hs le_rfl fun j => ?_
    by_cases hj : j = i
    · subst j; simpa using p.height.le
    · simp [Pi.single_eq_of_ne hj]
  exact (ae_all_iff.mpr h).and (p.ball S hs p.height.le (fun _ => le_rfl))

end Align

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
