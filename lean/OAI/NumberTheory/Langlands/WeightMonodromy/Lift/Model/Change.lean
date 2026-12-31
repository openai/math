module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Base
public import OAI.NumberTheory.Langlands.SenDensity
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.DiskGap
import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Change of finite model and root-disc geometry

One-variable lemma behind projection of tube points. In passing
to a larger finite model one can choose a polynomial map of
uniformizers preserving the *exact* depth function on the open unit
disc and mapping it onto itself.

Proof: on substituting, the two Eisenstein polynomials divide,
and their quotient is a unit at zero by evaluating. (Choose
the substitution appropriately if the smaller model is
unramified.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Polynomial

variable {p : ℕ} [Fact p.Prime]

namespace Model

variable (m : Model p)

lemma exists_eqn :
    ∃ P : (base p)[X], P.map (base p).subtype = ∏ a ∈ m.roots, (X - C a) := by
  let E := ∏ a ∈ m.roots, (X - C a)
  have hint : ∀ i, E.coeff i ∈ int p := by
    rw [← (int p).range_subtype, ← mem_map_range]
    refine Subring.prod_mem _ ?_
    intro a ha
    refine ⟨X - C ⟨a, m.roots_int _ ha⟩, ?_⟩
    simp
  change E ∈ (mapRingHom (base p).subtype).range
  rw [mem_map_range, Subring.range_subtype]
  intro i
  refine mem_base.mpr ⟨hint i, ?_⟩
  intro g hg
  let γ := MulSemiringAction.toRingHom (Gp p) (Cp p) g
  change γ (E.coeff i) = _
  suffices h : mapRingHom γ E = E by rw [← coeff_map, show E.map γ = E from h]
  rw [show E = _ from rfl, map_prod]
  refine Finset.prod_bijective (g • ·) (MulAction.bijective g) ?_ ?_
  · have h {t : Gp p} (ht : t ∈ inertia p) {a} (ha : a ∈ m.roots) : t • a ∈ m.roots := by
      obtain ⟨s, hs, rfl⟩ := (m.mem _).mp ha
      rw [← mul_smul]
      exact m.smul_mem ((inertia p).mul_mem ht hs)
    exact fun _ => ⟨h hg, fun ha => by simpa using h ((inertia p).inv_mem hg) ha⟩
  · intro a _
    change (X - C a).map γ = X - C (γ a)
    simp

/-- The Eisenstein equation. -/
def eqn : (base p)[X] := m.exists_eqn.choose

lemma map_eqn :
    m.eqn.map (base p).subtype = ∏ a ∈ m.roots, (X - C a) :=
  m.exists_eqn.choose_spec

lemma monic : m.eqn.Monic := by
  rw [(base p).subtype_injective.monic_map_iff, map_eqn]
  exact monic_prod_X_sub_C _ _

lemma norm_ev (x : Cp p) :
    ‖ev x m.eqn‖ = prodDist m.roots x := by
  rw [← eval_map_subtype, map_eqn, eval_prod, norm_prod]
  simp [prodDist, dist_eq_norm]

lemma ev_pi : ev m.pi m.eqn = 0 := by
  rw [← norm_eq_zero, norm_ev, prodDist]
  exact Finset.prod_eq_zero m.pi_mem (dist_self _)

lemma norm_ev_zero : ‖ev 0 m.eqn‖ = (p : ℝ)⁻¹ := by
  rw [norm_ev, prodDist, ← m.norm_eq, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun a ha => (dist_zero_left _).trans (m.norm_roots _ ha)

lemma dvd {P : (base p)[X]} (h : ev m.pi P = 0) : m.eqn ∣ P := by
  rw [← map_dvd_map _ (base p).subtype_injective m.monic, map_eqn]
  by_cases e : P.map (base p).subtype = 0
  · rw [e]; exact dvd_zero _
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots e m.roots.val).mpr
  apply (Multiset.le_iff_subset m.roots.nodup).mpr
  intro a ha
  obtain ⟨g, hg, rfl⟩ := (m.mem _).mp ha
  rw [mem_roots e, IsRoot.def, eval_map_subtype, ← smul_ev hg, h, smul_zero]

lemma deep_norm {x : Cp p} {h : ℕ} (hh : 1 < h)
    (hx : prodDist m.roots x ≤ radius p h) :
    ‖x‖ = ‖m.pi‖ :=
  norm_eq_of_prodDist_lt m.norm_roots m.norm_pos.le
    (m.norm_eq.symm ▸ hx.trans_lt (radius_lt p hh))

section

variable [LocalInput p]

lemma unif (a : base p) (ha : ‖(a : Cp p)‖ < 1) : m.eqn.coeff 0 ∣ a := by
  have e : ‖(m.eqn.coeff 0 : Cp p)‖ = (p : ℝ)⁻¹ := by
    rw [← ev_at_zero, norm_ev_zero]
  exact base_dvd _ _ ((LocalInput.discrete a ha).trans_eq e.symm)
    ((prime_inv_pos p).trans_eq e.symm)

lemma deep_eval {x : Cp p} {h : ℕ} (hh : 1 < h)
    (hx : prodDist m.roots x ≤ radius p h)
    (P : (base p)[X]) (hP : ‖ev m.pi P‖ ≤ radius p h) :
    ‖ev x P‖ ≤ radius p h := by
  have e : radius p h = ‖m.pi‖ ^ (m.roots.card * h) := by rw [pow_mul, m.norm_eq]; rfl
  rw [e] at hP ⊢
  exact base_bounded.ev_sat m.norm_lt m.norm_pos m.eqn m.ev_pi m.unif
    (m.deep_norm hh hx) _ (by rw [m.norm_ev, ← e]; exact hx) P hP

end

/-- A change of model `m ≤ n` with the polynomial chosen to pass
through zero. -/
structure Change (m n : Model p) where
  poly : (base p)[X]
  pi : ev n.pi poly = m.pi
  zero : ev 0 poly = 0

variable {m n : Model p}

lemma exists_change [LocalInput p] (hle : m ≤ n) : Nonempty (Change m n) := by
  obtain ⟨P, hP⟩ := hle
  obtain ⟨a, ha⟩ := n.unif (P.coeff 0) (by
    rw [← ev_at_zero, ← base_bounded.ev_disc _ n.norm_lt, hP]
    exact m.norm_lt)
  refine ⟨P - n.eqn * C a, ?_, ?_⟩
  · rw [map_sub, map_mul, hP, n.ev_pi, zero_mul, sub_zero]
  · rw [map_sub, map_mul, ev_C, ev_at_zero, ev_at_zero, ha]
    exact sub_self _

namespace Change

variable (t : Change m n) {x : Cp p}

lemma disk (hx : ‖x‖ < 1) : ‖ev x t.poly‖ < 1 := by
  rw [base_bounded.ev_disc _ hx, t.zero, norm_zero]
  exact zero_lt_one

lemma depth (hx : ‖x‖ < 1) :
    prodDist m.roots (ev x t.poly) = prodDist n.roots x := by
  obtain ⟨g, hg⟩ := n.dvd (P := m.eqn.comp t.poly) (by rw [ev_comp, t.pi, m.ev_pi])
  have hg0 : ‖ev 0 g‖ = 1 := by
    apply mul_left_cancel₀ (prime_inv_pos p).ne'
    rw [mul_one, ← n.norm_ev_zero, ← norm_mul, ← map_mul, ← hg, ev_comp, t.zero,
      m.norm_ev_zero, n.norm_ev_zero]
  have hgx : ‖ev x g‖ = 1 :=
    (base_bounded.norm_ev g hx.le).eq_of_not_lt fun h =>
      hg0.not_lt ((base_bounded.ev_disc _ hx).mp h)
  rw [← m.norm_ev, ← ev_comp, hg, map_mul, norm_mul, hgx, mul_one, n.norm_ev]

lemma surj (hx : ‖x‖ < 1) :
    ∃ y : Cp p, ‖y‖ < 1 ∧ ev y t.poly = x := by
  simp_rw [← eval_map_subtype]
  refine surj_disk _ (by rw [eval_map_subtype, t.zero, norm_zero]; exact zero_lt_one) ?_ _ hx
  intro b hb
  let r := max b ‖m.pi‖
  have hr : r ^ m.roots.card < 1 :=
    pow_lt_one₀ (m.norm_pos.le.trans (le_max_right ..)) (max_lt hb m.norm_lt)
      m.card_pos.ne'
  obtain ⟨y, hy, high⟩ := prodDist_near_one n.norm_roots n.norm_pos.le n.norm_lt hr
  rw [← t.depth hy] at high
  refine ⟨y, hy, ?_⟩
  rw [eval_map_subtype]
  by_contra! h
  apply high.not_ge
  exact prodDist_le (fun a ha => (m.norm_roots a ha).trans_le (le_max_right ..))
    (h.trans (le_max_left ..))

end Change

end Model

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
