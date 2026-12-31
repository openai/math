module

public import OAI.NumberTheory.Langlands.Param.Unitary
public import OAI.NumberTheory.Langlands.ParamTwist
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.TimeBound
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-!
# Unitarity criterion using time
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open HasTime
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] {P : Param G}

theorem exists_root (h : P ≠ 0) (g : G) : ∃ z, z ∈ P.roots g := by
  rw [← Multiset.card_pos_iff_exists_mem, card_roots, dim_pos_iff]
  exact h

theorem root_ne_zero {g : G} {z : ℂ} (hz : z ∈ P.roots g) : z ≠ 0 := by
  rintro rfl
  exact P.zero_notMem_roots g hz

theorem Unitary.norm_root (h : P.Unitary) {g : G} {z : ℂ} (hz : z ∈ P.roots g) :
    ‖z‖ = 1 :=
  FRep.norm_eq_one_of_bounded h.rep.bounded hz

theorem Unitary.roots_inv (h : P.Unitary) (g : G) :
    P.roots g⁻¹ = (P.roots g).map conj := by
  rw [P.roots_inv]
  exact Multiset.map_congr rfl fun _ hz => Complex.inv_eq_conj (h.norm_root hz)

theorem Unitary.norm_det (h : P.Unitary) (g : G) : ‖P.det g‖ = 1 := by
  rw [← prod_roots]
  change normHom (P.roots g).prod = 1
  rw [map_multiset_prod]
  exact Multiset.prod_eq_one fun _ ha =>
    let ⟨_, hz, e⟩ := Multiset.mem_map.mp ha
    e.symm.trans (h.norm_root hz)

variable [HasTime G]

/-- Unitarity read from any single nonzero-time element. -/
theorem unitary_iff (P : Param G) (g : G) (hg : time g ≠ 0) :
    P.Unitary ↔ ∀ z ∈ P.roots g, ‖z‖ = 1 :=
  ⟨fun h _ => h.norm_root,
    fun h => (FRep.UNITARY_iff _).mpr
      ⟨P.isContinuous_rep, P.semisimple_rep.bounded P.isContinuous_rep hg h⟩⟩

/-- For a simple parameter a single root suffices. -/
theorem Simple.unitary_iff (hp : P.Simple) {g : G} (hg : time g ≠ 0) {z : ℂ}
    (hz : z ∈ P.roots g) : P.Unitary ↔ ‖z‖ = 1 :=
  ⟨fun h => h.norm_root hz,
    fun h => (FRep.UNITARY_iff _).mpr
      ⟨P.isContinuous_rep, FRep.Simple.bounded hp P.isContinuous_rep hg hz h⟩⟩

private theorem twist_norm (g : G) (s z : ℂ) :
    ‖Complex.exp (s * time g) * z‖ = 1 ↔ ‖z‖ = Real.exp (-s.re * time g) := by
  rw [norm_mul, ← expChar_apply, norm_expChar, neg_mul, Real.exp_neg,
    ← one_div, eq_div_iff (Real.exp_ne_zero _), mul_comm]

theorem unitary_twist_iff (P : Param G) (g : G) (hg : time g ≠ 0) (s : ℂ) :
    (P.twist s).Unitary ↔ ∀ z ∈ P.roots g, ‖z‖ = Real.exp (-s.re * time g) := by
  rw [unitary_iff _ g hg, roots_twist]
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    twist_norm]

theorem Simple.unitary_twist_iff (hp : P.Simple) {g : G} (hg : time g ≠ 0) {z : ℂ}
    (hz : z ∈ P.roots g) (s : ℂ) :
    (P.twist s).Unitary ↔ ‖z‖ = Real.exp (-s.re * time g) := by
  rw [← twist_norm]
  apply ((simple_twist ..).mpr hp).unitary_iff hg
  rw [roots_twist]
  exact Multiset.mem_map.mpr ⟨_, hz, rfl⟩

theorem unitary_twist_of_re_zero (P : Param G) {s : ℂ} (hs : s.re = 0) :
    (P.twist s).Unitary ↔ P.Unitary := by
  obtain ⟨g, hg⟩ := exists_pos (G := G)
  rw [unitary_twist_iff _ g hg.ne', unitary_iff _ g hg.ne', hs]
  simp

theorem Unitary.norm_root_twist (h : P.Unitary) (s : ℂ) {g : G} {z : ℂ}
    (hz : z ∈ (P.twist s).roots g) :
    ‖z‖ = Real.exp (s.re * time g) := by
  rw [roots_twist] at hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
  rw [norm_mul, h.norm_root hx, mul_one, ← expChar_apply, norm_expChar]

theorem Unitary.twist_iff (hu : P.Unitary) (hn : P ≠ 0) (s : ℂ) :
    (P.twist s).Unitary ↔ s.re = 0 := by
  refine ⟨fun h => ?_, fun hs => (unitary_twist_of_re_zero _ hs).mpr hu⟩
  obtain ⟨g, hg⟩ := exists_pos (G := G)
  obtain ⟨z, hz⟩ := exists_root hn g
  rw [unitary_twist_iff _ g hg.ne'] at h
  have ht := h z hz
  rw [hu.norm_root hz, eq_comm, Real.exp_eq_one_iff] at ht
  exact neg_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hg.ne')

theorem Unitary.twist_re_inj (hu : P.Unitary) (hn : P ≠ 0) {Q : Param G}
    (hq : Q.Unitary) {s t : ℂ} (e : P.twist s = Q.twist t) : s.re = t.re := by
  have : (P.twist (s - t)).Unitary := by
    rw [sub_eq_add_neg, twist_add, e, twist_twist, add_neg_cancel, twist_zero]
    exact hq
  exact sub_eq_zero.mp ((hu.twist_iff hn _).mp this)

/-- Every simple parameter is a real twist of a unitary one. -/
theorem Simple.exists_unitary (hp : P.Simple) :
    ∃ (Q : Param G) (x : ℝ), Q.Simple ∧ Q.Unitary ∧ Q.twist x = P := by
  obtain ⟨g, hg⟩ := exists_pos (G := G)
  obtain ⟨z, hz⟩ := exists_root hp.ne_zero g
  let x := Real.log ‖z‖ / time g
  refine ⟨P.twist (-(x : ℂ)), x, (simple_twist ..).mpr hp, ?_, by simp⟩
  rw [hp.unitary_twist_iff hg.ne' hz, Complex.neg_re, Complex.ofReal_re, neg_neg]
  rw [show x * time g = Real.log ‖z‖ from div_mul_cancel₀ _ hg.ne',
    Real.exp_log (norm_pos_iff.mpr (root_ne_zero hz))]

end OAI.NumberTheory.Langlands.Param
