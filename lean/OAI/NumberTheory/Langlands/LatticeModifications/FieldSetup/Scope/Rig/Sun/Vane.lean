module

import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
public import OAI.NumberTheory.Langlands.LatticeModifications.MoveScale

/-!
# Wind loading on a star
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Gale AlgebraicGeometry.Langlands.Berk

variable {p : Nat.Primes}
namespace Sun

open AlgebraicGeometry.Langlands

variable {q : Finset (K p)} {T₀ : K p} {L R L' R' : ℝ}
    (g : Sun q T₀ L R L' R')

def gust (s : g.X.Pt) := Real.log (max ‖s g.T‖ 1)

lemma exp_gust (s) : Real.exp (g.gust s) = max ‖s g.T‖ 1 :=
  Real.exp_log (by positivity)

lemma gust_nonneg (s) : 0 ≤ g.gust s := Real.log_nonneg (le_max_right ..)

lemma gust_le (hl : 0 ≤ L') (s) : g.gust s ≤ L' := by
  rw [← Real.exp_le_exp,exp_gust]
  exact max_le (g.outer s) (Real.one_le_exp hl)

lemma norm_gust (s) : ‖s g.T‖ ≤ Real.exp (g.gust s) := by
  rw [exp_gust]; exact le_max_left ..

lemma small_leg {s : g.X.Pt} {a} (ha : a ∈ q)
    (h : ‖s g.T - a‖ ≤ Real.exp (-R)) : ‖s g.T‖ ≤ 1 := by
  rw [← sub_add_cancel (s g.T) a]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (h.trans (Real.exp_le_one_iff.mpr (by have := g.rpos; linarith))) (g.bound a ha))

private def hub := ∏ a ∈ q, (g.T - algebraMap (K p) g.X.A a)

private lemma hub_eval (s : g.X.Pt) : ‖s g.hub‖ = ∏ a ∈ q, ‖s g.T - a‖ := by
  simp [hub,map_prod,norm_prod]

private lemma hub_lo (hr : 0 ≤ R') (s : g.X.Pt) :
    Real.exp (q.card * g.gust s - R') ≤ ‖s g.hub‖ := by
  rw [hub_eval]
  let x := BLine.pt (s g.T)
  have e (a) : ‖s g.T - a‖ = x a := by rw [← dist_eq_norm]; rfl
  have e0 : x 0 = ‖s g.T‖ := by rw [← e,sub_zero]
  simp_rw [e]
  by_cases h : ‖s g.T‖ ≤ 1
  · rw [gust,max_eq_right h,Real.log_one,mul_zero,zero_sub]
    by_cases k : ∃ a ∈ q, x a < 1
    · obtain ⟨a,ha,k⟩ := k
      rw [g.toSeparated.prod_inner ha k,← e]
      exact g.inner _ _ ha
    · push Not at k
      exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)).trans (Finset.one_le_prod₀ k)
  · push Not at h
    refine (Real.exp_le_exp.mpr (sub_le_self _ hr)).trans ?_
    rw [g.toSeparated.prod_outer (by rwa [e0]),Real.exp_nat_mul,g.exp_gust,max_eq_left h.le,e0]

lemma vane (hr : 0 ≤ R') : ∃ u : g.X.A, g.t u = 1 ∧
    ∀ s : g.X.Pt, ‖s u‖ ≤ Real.exp (R' - q.card * g.gust s) := by
  have ne (s : g.X.Pt) : 0 < ‖s g.hub‖ :=
    (Real.exp_pos _).trans_le (g.hub_lo hr s)
  obtain ⟨v,hv⟩ : IsUnit g.hub := (Affinoid.isUnit_iff (K p) _).mpr fun s =>
    norm_pos_iff.mp (ne s)
  let u := algebraMap (K p) g.X.A (g.t g.hub) * ↑v⁻¹
  have eu (s : g.X.Pt) : s u * s g.hub = g.t g.hub := by
    dsimp [u]
    rw [← map_mul,mul_assoc,← hv,Units.inv_mul,mul_one,AlgHom.commutes]
    rfl
  refine ⟨u,mul_right_cancel₀ (norm_pos_iff.mp (ne g.t)) (by rw [eu,one_mul]),?_⟩
  intro s
  rw [← mul_le_mul_iff_of_pos_right (ne s),← norm_mul,eu,g.hub_eval,g.origin,
    Finset.prod_eq_one g.toSeparated.apart]
  exact le_trans (by rw [← Real.exp_add]; ring_nf; simp)
    (mul_le_mul_of_nonneg_left (g.hub_lo hr s) (Real.exp_pos _).le)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (l : S.Scope p)

lemma vane_pow (hr : 0 ≤ R') (m n : ℕ) :
    ∃ u : (Band l g.X).B, (voice l g.X g.t).app u = 1 ∧
      ∀ s : g.X.Pt, ‖(voice l g.X s).app u‖ ≤
        Real.exp (m / (p.val:ℝ)^n * (R' - q.card * g.gust s)) := by
  obtain ⟨x,e,h⟩ := g.vane hr
  let Q := Band l g.X
  let : CharP Q.B p.val := inferInstanceAs (CharP Q.B l.ground.p)
  let : PerfectRing Q.B p.val := Q.perf
  obtain ⟨u,hu⟩ := (iterateFrobeniusEquiv Q.B p.val n).surjective (liftB l g.X x ^ m)
  rw [iterateFrobeniusEquiv_apply,iterateFrobenius_def] at hu
  have eval (s : g.X.Pt) : ((voice l g.X s).app u) ^ (p.val^n) = (s x)^m := by
    rw [← map_pow,hu,map_pow,liftB_eval]
  have hp : 0 < p.val := p.prop.pos
  refine ⟨u,?_,?_⟩
  · apply (iterateFrobeniusEquiv (K p) p.val n).injective
    rw [map_one,iterateFrobeniusEquiv_apply,iterateFrobenius_def,eval,e,one_pow]
  · intro s
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (show p.val^n ≠ 0 from by positivity), ← norm_pow,eval,norm_pow,← Real.exp_nat_mul]
    push_cast
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity),Real.exp_nat_mul]
    gcongr
    exact h s

lemma backlight :
    ∃ u : (Band l g.X).B, (voice l g.X g.t).app u = 1 ∧
      (∀ s, ‖(voice l g.X s).app u‖ ≤ Real.exp (q.card * g.gust s)) ∧
      ∀ (s : g.X.Pt), (∃ a ∈ q, ‖s g.T - a‖ ≤ Real.exp (-R)) →
        ‖(voice l g.X s).app u‖ ≤ Real.exp (-R) := by
  classical
  have one : ‖g.t g.hub‖ = 1 := by
    rw [hub_eval, g.origin, Finset.prod_eq_one g.toSeparated.apart]
  let u := liftB l g.X (g.hub * algebraMap _ _ (g.t g.hub)⁻¹)
  have norm (s) : ‖(voice l g.X s).app u‖ = ∏ a ∈ q, ‖s g.T - a‖ := by
    rw [liftB_eval, map_mul, s.commutes, norm_mul, hub_eval, Algebra.algebraMap_self_apply,
      norm_inv, one, inv_one, mul_one]
  have le (s : g.X.Pt) (a) (ha : a ∈ q) : ‖s g.T - a‖ ≤ Real.exp (g.gust s) := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (g.norm_gust s) ?_)
    rw [norm_neg]; exact (g.bound _ ha).trans (Real.one_le_exp (g.gust_nonneg s))
  refine ⟨u, ?_, fun s => ?_, ?_⟩
  · rw [liftB_eval, map_mul, g.t.commutes]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [one]; exact one_ne_zero))
  · rw [norm, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (le s)
  · rintro s ⟨a, ha, h⟩
    have e : Real.exp (g.gust s) = 1 := by
      rw [exp_gust, max_eq_right (g.small_leg ha h)]
    rw [norm, ← Finset.mul_prod_erase _ _ ha]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun b hb => (le s b (Finset.mem_of_mem_erase hb)).trans e.le))).trans h

end Sun
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
