module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Roll
public import OAI.NumberTheory.RankCircuits.LT.Base.Degree

/-!
# Local transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {F E : Type} [NormedField F] [NormedField E]

lemma iso_symm {e : F ≃+* E} (he : Isometry e) : Isometry e.symm := by
  intro x y
  rw [← he, e.apply_symm_apply, e.apply_symm_apply]

/-- Transport GL across an isometry of fields. -/
def isoG {e : F ≃+* E} (he : Isometry e) : GL2 F ≃ₜ* GL2 E where
  toFun := GL2.map e
  invFun := GL2.map e.symm
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' := map_mul _
  continuous_toFun := GL2.continuous_map he.continuous
  continuous_invFun := GL2.continuous_map (iso_symm he).continuous

lemma fluct_isoG {e : F ≃+* E} (he : Isometry e) (g : GL2 F) :
    Amp.fluct (isoG he g) = Amp.fluct g := by
  have n (x : F) : ‖e x‖ = ‖x‖ := by simpa using he.dist_eq x 0
  have d (x : F) : ‖e x - 1‖ = ‖x - 1‖ := by rw [← n (x-1), map_sub, map_one]
  change Amp.fluct (GL2.map (e : F →+* E) g) = _
  simp [Amp.fluct, d, n]

lemma rough_isoG {e : F ≃+* E} (he : Isometry e) {A : Amp (GL2 F)} (r : A.Rough id) :
    (A.push (isoG he)).Rough id := by
  let i := isoG he
  obtain ⟨C,hC,K,hK,h⟩ := r.push (map_continuous i)
  refine ⟨C,hC,K,hK,?_⟩
  have hy : Tendsto i.symm (𝓝 1) (𝓝 1) := by simpa using (map_continuous i.symm).tendsto 1
  filter_upwards [hy.eventually h] with g hg
  rw [id_eq, ContinuousMulEquiv.apply_symm_apply, ← fluct_isoG he (i.symm g),
    show isoG he (i.symm g) = g from i.apply_symm_apply g] at hg
  exact hg

end Arch

open Arch
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Spot
variable (v : Spot K none)

/-- Isomorphism to real GL₂. -/
def realG (d : v.deg = 1) : GL2 v.F ≃ₜ* GL2 ℝ := isoG (v.real_isometry d)

/-- Isomorphism to complex GL₂. -/
def cplxG (d : v.deg = 2) : GL2 v.F ≃ₜ* GL2 ℂ := isoG (v.cplx_isometry d)

end Spot

namespace Knob
variable (h : Knob) (v : Spot K none)

def loc : Amp (GL2 v.F) :=
  if d : v.deg = 1 then h.real.push (v.realG d).symm
  else h.complex.push (v.cplxG (v.arch_cases.resolve_left d)).symm

lemma loc_real (d : v.deg = 1) : h.loc v = h.real.push (v.realG d).symm :=
  dite_eq_left d

lemma loc_complex (d : v.deg = 2) : h.loc v = h.complex.push (v.cplxG d).symm :=
  dite_eq_right (by omega)

lemma smooth_loc : (h.loc v).Smooth := by
  rcases v.arch_cases with d|d
  · rw [h.loc_real _ d]; exact h.smooth_real.push_equiv _
  · rw [h.loc_complex _ d]; exact h.smooth_complex.push_equiv _

lemma rough_loc : (h.loc v).Rough id := by
  rcases v.arch_cases with d|d
  · rw [h.loc_real _ d]
    exact rough_isoG (iso_symm (v.real_isometry d)) h.rough_real
  · rw [h.loc_complex _ d]
    exact rough_isoG (iso_symm (v.cplx_isometry d)) h.rough_complex

lemma push_real (d : v.deg = 1) {p : v.F →+* ℝ} (hp : Continuous p) :
    (h.loc v).push (GL2.map p) = h.real := by
  let q := p.comp ((v.real d).symm : ℝ →+* v.F)
  have qc : Continuous q := hp.comp (iso_symm (v.real_isometry d)).continuous
  have qi : q = RingHom.id ℝ := by
    ext x
    exact Rat.denseRange_cast.induction_on x (isClosed_eq qc continuous_id)
      (fun _ ↦ map_ratCast q _)
  rw [h.loc_real _ d, Amp.push_push _ (map_continuous _) (GL2.continuous_map hp)]
  change h.real.push (GL2.map q) = h.real
  rw [qi]; exact Amp.push_id _

lemma push_complex (d : v.deg = 2) {p : v.F →+* ℂ} (hp : Continuous p) :
    (h.loc v).push (GL2.map p) = h.complex := by
  let q := p.comp ((v.cplx d).symm : ℂ →+* v.F)
  have qc : Continuous q := hp.comp (iso_symm (v.cplx_isometry d)).continuous
  rw [h.loc_complex _ d, Amp.push_push _ (map_continuous _) (GL2.continuous_map hp)]
  change h.complex.push (GL2.map q) = h.complex
  rcases Complex.ringHom_eq_id_or_conj_of_continuous qc with e|e
  · rw [e]; exact Amp.push_id _
  · rw [e]; exact h.push_conjG

/-- Naturality for split maps of archimedean spots. -/
lemma push_loc (w : Spot L none) {p : v.F →+* w.F} (hp : Continuous p)
    (e : v.deg = w.deg) : (h.loc v).push (GL2.map p) = h.loc w := by
  rcases w.arch_cases with d|d
  · apply Amp.push_injective (map_continuous (w.realG d)) (w.realG d).injective
    rw [Amp.push_push _ (GL2.continuous_map hp) (map_continuous _)]
    let q : w.F →+* ℝ := w.real d
    have qc : Continuous q := (w.real_isometry d).continuous
    exact (h.push_real v (e.trans d) (p := q.comp p) (qc.comp hp)).trans (h.push_real w d qc).symm
  · apply Amp.push_injective (map_continuous (w.cplxG d)) (w.cplxG d).injective
    rw [Amp.push_push _ (GL2.continuous_map hp) (map_continuous _)]
    let q : w.F →+* ℂ := w.cplx d
    have qc : Continuous q := (w.cplx_isometry d).continuous
    exact (h.push_complex v (e.trans d) (p := q.comp p) (qc.comp hp)).trans (h.push_complex w d qc).symm

end Knob
namespace Arch

/-- A positive real, as a unit, is a power of every nonzero degree. -/
lemma real_power (n : ℕ) (hn : n ≠ 0) (x : ℝˣ) (hx : 0 < (x:ℝ)) : ∃ y, y^n = x := by
  refine ⟨Arch.ray ℝ (Real.log x / n), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Arch.val_real_ray, ← Real.exp_nat_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hn), Real.exp_log hx]

lemma complex_power (n : ℕ) (hn : n ≠ 0) (x : ℂˣ) : ∃ y, y^n = x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x:ℂ) (Nat.pos_of_ne_zero hn)
  have hy' : y ≠ 0 := by rintro rfl; rw [zero_pow hn] at hy; exact x.ne_zero hy.symm
  exact ⟨Units.mk0 y hy', Units.ext (by simpa)⟩

end Arch
namespace Knob
variable (h : Knob) (v : Spot K none)

lemma within_power (n : ℕ) (hn : n ≠ 0) :
    (h.loc v).Within {g | ∃ x, x^n = det g} := by
  rcases v.arch_cases with d|d
  · rw [h.loc_real _ d]
    refine (h.within_real.push _).mono ?_
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨x,hx⟩ := real_power n hn _ (pos_real.mp hg)
    let e : ℝ →+* v.F := (v.real d).symm
    refine ⟨Units.map e.toMonoidHom x, ?_⟩
    rw [← map_pow, hx]; exact (det_map g e).symm
  · apply (Amp.within_univ _).mono
    intro g _
    obtain ⟨x,hx⟩ := complex_power n hn (Units.map (v.cplx d).toMonoidHom (det g))
    refine ⟨Units.map (v.cplx d).symm.toMonoidHom x, ?_⟩
    rw [← map_pow, hx]
    ext; exact (v.cplx d).symm_apply_apply _

end Knob
end OAI.NumberTheory.RankCircuits.LT
