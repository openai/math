module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchPressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchChord
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.SignalBasic
public import OAI.NumberTheory.Langlands.MotionArc.Arc
public import OAI.NumberTheory.Langlands.MotionRational
public import OAI.NumberTheory.Langlands.Param.IndDefs
import OAI.NumberTheory.Langlands.ParamInd
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import Mathlib.MeasureTheory.Group.Integral

/-!
# Conjugacy average of signal at arch chords

Turns into induction on global parameters along the motion arc of the base field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open _root_.MeasureTheory
open scoped ComplexConjugate

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)

/-- Projection of the rational motion to K. -/
def π : ZF K (.id ℚ) →ₜ* K :=
  (ContinuousMonoidHom.snd ..).comp (ZF.subtype ..)

variable {K}

lemma π_apply (z : ZF K (.id ℚ)) : π K z = z.2 := rfl

lemma π_surj : Function.Surjective (π K) := fun k =>
  ⟨(1, (KF.rational _ _).symm k), rfl⟩

variable (K)

/-- Canonical arc. -/
def axis : MotionArc K (.id ℚ) e :=
  .incl K e rfl

variable {K}

set_option backward.isDefEq.respectTransparency.types false in
lemma π_map (z) : π K ((axis K e).map z) = z.2 := by
  simp [π_apply, axis]

lemma π_mem (z) : π K ((axis K e).map z) ∈ galMask K (fieldMask e) := by
  rw [π_map]
  exact (mem_galMask_fieldMask ..).mpr z.2.property

lemma π_mem_iff (z : ZF K (.id ℚ)) :
    π K z ∈ galMask K (fieldMask e) ↔ z ∈ (axis K e).map.toMonoidHom.range := by
  constructor
  · intro h
    let k : KF K e := ⟨_, (mem_galMask_fieldMask ..).mp h⟩
    refine ⟨(z.1, k), Prod.ext rfl (Subtype.ext ?_)⟩
    exact π_map e _
  · rintro ⟨z, rfl⟩
    exact π_mem ..

lemma index_fieldMask : (fieldMask e).toSubgroup.index = Module.finrank ℚ F := by
  refine (e.index_range e.finite).trans ?_
  rw [Subsingleton.elim e.base (algebraMap ℚ F), RingHom.degree_algebraMap]

lemma index_axis (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] :
    (axis K e).map.toMonoidHom.range.index = Module.finrank ℚ F := by
  have : (axis K e).map.toMonoidHom.range =
      (galMask K (fieldMask e)).toSubgroup.comap (π K).toMonoidHom := by
    ext z
    exact (π_mem_iff ..).symm
  rw [this, Subgroup.index_comap_of_surjective, galMask.index, index_fieldMask]
  exact π_surj

namespace ProbeData

variable {e} {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {d : ProbeData ι (fieldMask e)} {P : d.I ⊕ d.J → Param (ZF K e)}
  {m : Modulation (fieldMask e)}

variable (d P m) in
def both (i : d.I) (j : d.J) := d.duo P i j + (d.duo P i j).dual

variable (d m) in
def factor (i : d.I) (j : d.J) : ℝ :=
  d.pairMass m i j / (d.size (.inl i) * (d.size (.inr j) : ℝ))

variable [Stabilizers K] [PeriodRings]
namespace Primed

open MeasureTheory.Langlands RepresentationTheory.Langlands

lemma unitary (h : d.Primed P) (i) : (P i).Unitary := by
  rw [← (h.flat i).comp_snd]
  exact (Param.unitary_of_compact _).comp _

lemma unitary_duo (h : d.Primed P) (i j) : (d.duo P i j).Unitary :=
  (h.unitary _).mul (h.unitary _).dual

lemma char_face (h : d.Primed P) (i) (z) :
    (d.face P i).char ⟨π K ((axis K e).map z), π_mem ..⟩ = (P i).char z := by
  refine Eq.trans ?_ (h.flat i z.1 z.2).symm
  change (P i).char (1, fieldMask.toKF K e _) = _
  exact congrArg (fun k => (P i).char (1, k)) (Subtype.ext (π_map e z))

private lemma H_map (h : d.Primed P) (hm : m.Basic) (z)
    (hz : Dawn (π K ((axis K e).map z))) :
    2 * Module.finrank ℚ F * (d.H (d.face P) m (π K ((axis K e).map z)) : ℂ) =
      ∑ i, ∑ j, d.factor m i j * (d.both P i j).char z := by
  have hr (i j) :
      d.r m i j (galMask.gal K (fieldMask e) ⟨_, π_mem e z⟩) = d.pairMass m i j := by
    rcases hz with h1|h2
    · rw [show galMask.gal K (fieldMask e) ⟨_, π_mem e z⟩ = 1 from Subtype.ext h1, r_one]
    · change Chord (galMask.gal K (fieldMask e) ⟨_, π_mem e z⟩) at h2
      exact r_of_invar (h.chord_invar h2) (hm.chord_invar h2) i j
  rw [d.H_mem _ m (π_mem ..), HMask, index_fieldMask, Complex.ofReal_div,
    Complex.ofReal_natCast, mul_assoc, mul_div_cancel₀, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.add_conj]
  · simp only [map_sum, ← Finset.sum_add_distrib, hr, block, h.char_face]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [both, Param.char_add, Pi.add_apply, Param.char_dual, (h.unitary_duo ..).char_inv, duo,
      Param.char_mul, Pi.mul_apply, Param.char_dual, (h.unitary _).char_inv, factor]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      map_mul, map_div₀, map_natCast, Complex.conj_ofReal, starRingEnd_self_apply]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'

private lemma section_entry (h : d.Primed P) (hm : m.Basic)
    (s : CosetSection (axis K e).map.toMonoidHom)
    [DecidableEq (ZF K (.id ℚ) ⧸ (axis K e).map.toMonoidHom.range)]
    (z) (hz : Dawn (π K z)) (c) :
    2 * Module.finrank ℚ F *
      (d.H (d.face P) m (π K ((s c)⁻¹ * z * s c)) : ℂ) =
      ∑ i, ∑ j, d.factor m i j *
        (if z • c = c then (d.both P i j).char (s.cocycle z c) else 0) := by
  by_cases hc : z • c = c
  · simp only [ite_eq_left hc]
    have h' : Dawn (π K ((s c)⁻¹ * z * s c)) := by
      rw [map_mul, map_mul, map_inv]
      simpa only [inv_inv] using hz.conj (π K (s c))⁻¹
    have he : (s c)⁻¹ * z * s c = (axis K e).map (s.cocycle z c) := by
      rw [mul_assoc, ← s.mul_cocycle, hc, inv_mul_cancel_left]
      rfl
    rw [he] at h' ⊢
    exact h.H_map hm _ h'
  · have hn : π K ((s c)⁻¹ * z * s c) ∉ galMask K (fieldMask e) := by
      rw [π_mem_iff, mul_assoc, ← QuotientGroup.eq]
      exact fun he => hc (by rw [← s.mk_apply c]; exact he.symm)
    simp only [ite_eq_right hc, H_notMem d (d.face P) m hn, Complex.ofReal_zero, mul_zero,
      Finset.sum_const_zero]

private lemma section_sum (h : d.Primed P) (hm : m.Basic)
    (s : CosetSection (axis K e).map.toMonoidHom)
    [Fintype (ZF K (.id ℚ) ⧸ (axis K e).map.toMonoidHom.range)]
    (z) (hz : Dawn (π K z)) (u : K) :
    2 * Module.finrank ℚ F *
      (∑ c, d.H (d.face P) m
        (((π K (s c))⁻¹ * u) * π K z * ((π K (s c))⁻¹ * u)⁻¹) : ℂ) =
      ∑ i, ∑ j, d.factor m i j *
        ((d.both P i j).ind (axis K e).map).char z := by
  classical
  obtain ⟨t, rfl⟩ := π_surj u
  have hg : Param.GoodInd (axis K e).map := ⟨(axis K e).map_isOpenEmbedding, inferInstance⟩
  have hz' : Dawn (π K (t * z * t⁻¹)) := by rw [map_mul, map_mul, map_inv]; exact hz.conj _
  have he (v) : ((π K v)⁻¹ * π K t) * π K z * ((π K v)⁻¹ * π K t)⁻¹ =
      π K (v⁻¹ * (t * z * t⁻¹) * v) := by simp [mul_assoc]
  simp_rw [he, Finset.mul_sum, h.section_entry hm s _ hz']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Param.char_ind _ hg s, Param.char_conj]

variable [MeasurableSpace K] [BorelSpace K]

lemma dawn_signal (h : d.Primed P) (hm : m.Basic) (z) (hz : Dawn (π K z)) :
    2 * (Module.finrank ℚ F : ℂ)^2 * d.theta (d.face P) m (π K z) =
      ∑ i, ∑ j, d.factor m i j * ((d.both P i j).ind (axis K e).map).char z := by
  let s : CosetSection (axis K e).map.toMonoidHom := default
  let C := ZF K (.id ℚ) ⧸ (axis K e).map.toMonoidHom.range
  let : Fintype C := Fintype.ofFinite _
  let f (u : K) : ℂ := d.H (d.face P) m (u * π K z * u⁻¹)
  have hf : Continuous f :=
    Complex.continuous_ofReal.comp ((h.continuous_H hm _).comp
      ((continuous_id.mul continuous_const).mul continuous_id.inv))
  have hi (c : C) : Integrable (fun u => f ((π K (s c))⁻¹ * u)) (haarProb K) :=
    (hf.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : ∫ u, f u ∂haarProb K = d.theta (d.face P) m (π K z) :=
    integral_complex_ofReal
  have hc : Fintype.card C = Module.finrank ℚ F := by
    rw [← Nat.card_eq_fintype_card]
    exact index_axis e K
  calc _ = ∫ u, 2 * Module.finrank ℚ F * (∑ c : C, f ((π K (s c))⁻¹ * u)) ∂haarProb K := by
              rw [integral_const_mul, integral_finsetSum _ (fun c _ => hi c)]
              simp_rw [integral_mul_left_eq_self, he, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
              ring
       _ = _ := by
              rw [show (fun u => 2 * Module.finrank ℚ F * (∑ c : C, f ((π K (s c))⁻¹ * u))) =
                fun _ => _ from funext (fun u => h.section_sum hm s z hz u)]
              simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Primed
