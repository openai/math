module

public import OAI.NumberTheory.Langlands.Price.Vertical
public import OAI.NumberTheory.Langlands.Price.PeakDef
import OAI.NumberTheory.Langlands.Price.Pivot.PivotRecursion

/-!
# Pivot estimate: one step
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open Polynomial Expansion Metric

namespace Expansion

public lemma pull_high {p : ℂ[X]} {a b : ℂ} {D d : ℕ} {M R : ℝ}
    (dg : p.natDegree ≤ D) (l : d ≤ D) (c : ∀ i > d, ‖p.coeff i‖ ≤ M)
    (u : ‖a‖ + ‖b‖ ≤ R) (i : ℕ) (hi : d < i) :
    ‖(pull a b p).coeff i‖ ≤ cost D R * M := by
  let q := ∑ j ∈ Finset.range (d+1), C (p.coeff j) * X^j
  have qc j : q.coeff j = if j ≤ d then p.coeff j else 0 := by
    simp [q]
  have qd : q.natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun j h => by rw [qc,ite_eq_right (not_le.mpr h)])
  have pc j : ‖(p-q).coeff j‖ ≤ M := by
    rw [coeff_sub,qc]
    split
    · simpa using (norm_nonneg _).trans (c i hi)
    · simpa using c j (by omega)
  have h (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖(pull a b p - pull a b q).eval z‖ ≤ cost D R * M := by

    rw [eval_sub,eval,eval,← eval_sub]
    refine bound_eval (by compute_degree!; omega) pc
      ((norm_add_le ..).trans (le_trans ?_ u))
    rw [norm_mul]; gcongr; exact mul_le_of_le_one_right (norm_nonneg _) hz
  have t := unit_coeff h i
  rwa [coeff_sub,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
    ((deg a b q).trans qd) hi),sub_zero] at t

end Expansion

variable {C : TriCat.{0}} {P : ℂ → Price C} {F : C → ℂ[X]} {z a : ℂ} {r j : ℝ}

namespace Pivot

private lemma im_change (ha : a.im = 0) :
    (a+r*z).im = r*z.im := by simp [ha]

private lemma pos (ha : a.im = 0) (rp : 0 < r) (p : 0 < z.im) :
    0 < (a+r*z).im := by rw [im_change ha]; positivity

private lemma twist (rp : 0 < r) (ξ v : ℂ) :
    ((r*ξ)^2 * v).im ≤ j*(r*ξ).im ↔
      (ξ^2 * (r*v)).im ≤ j*ξ.im := by
  rw [show (r*ξ)^2*v = (r:ℂ) * (ξ^2*(r*v)) by ring, Complex.mul_im,
    Complex.mul_im (r:ℂ) ξ, Complex.ofReal_re, Complex.ofReal_im,zero_mul,zero_mul,
    add_zero,add_zero,mul_left_comm j,mul_le_mul_iff_of_pos_left rp]


private lemma twist_input {J : ℝ} {D : ℕ} (ha : a.im = 0) (rp : 0 < r)
    (h : Vertical P J) (pv : Pivot P r j) (f : PolyOn P uhp F D) :
    let Q := fun x => P (a+r*x)
    Vertical Q J ∧ Pivot Q 1 j ∧ PolyOn Q uhp (fun X => pull a r (F X)) D := by
  intro Q
  have q := f.affine (t := uhp) (a := a) (b := r) (fun _ => pos ha rp)
  have v {z : ℂ} (p : 0 < z.im) : velocities Q z = _ :=
    (h.germ (pos ha rp p)).affine_velocities
  refine ⟨⟨h.nonneg, fun p => q.toGerm (upper_nhds p), ?_⟩, ?_, q⟩
  · intro z p t m
    obtain ⟨u,hu,rfl⟩ := (v p).le m
    have l := h.disk (pos ha rp p) _ hu
    rw [im_change ha,Complex.ofReal_mul] at l
    convert l using 1; congr 1; ring
  · intro z p ξ y n t m
    obtain ⟨u,hu,rfl⟩ := (v p).le m
    exact (twist rp _ _).mp (pv (pos ha rp p) _ (by simp [ha,y])
      (by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le]
          exact mul_le_of_le_one_right rp.le n) _ hu)


private lemma twist_out (rp : 0 < r) (g : ∀ z : ℂ, 0 < z.im → Germ P z)
    (h : ∀ a : ℂ, a.im = 0 → ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ 1/16 →
      ∀ v ∈ velocities (fun x => P (a+r*x)) z, (z^2 * v).im ≤ j*z.im) :
    Pivot P (r/16) j := by
  intro z p ξ y n t m
  let a := z-ξ
  let w := ξ/r
  have ha : a.im = 0 := by simp [a,y]
  have wp : 0 < w.im := by unfold w; rw [Complex.div_ofReal_im,y]; positivity
  have rwξ : (r:ℂ)*w = ξ := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr rp.ne')
  have wn : ‖w‖ ≤ 1/16 := by
    unfold w; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg rp.le, div_le_iff₀ rp]
    linarith
  rw [← rwξ]
  refine (twist rp w t).mpr (h a ha w wp wn (r*t) ?_)
  rw [(g _ (pos ha rp wp)).affine_velocities,rwξ,show a+ξ = z by simp [a]]
  exact ⟨t,m,rfl⟩

end Pivot

variable {D d : ℕ} {Y A : ℝ}

public lemma Drop.vertical (f : Drop P F D d Y A) : Vertical P D :=
  f.initial.toVertical f.poly.isPolyOn (by positivity)

namespace Pivot

private lemma high_change (f : Drop P F D d Y A) (ha : a.im = 0)
    (rp : 0 < r) (l : r ≤ Y) (y : z.im = 1/4) (n : ‖z‖ ≤ 1/2) (X) (i) (di : d < i) :
    ‖(pull a r (F X)).coeff i‖ ≤ Expansion.cost D 6 * A * (r/Y) * (P (a+r*z)).mass X := by
  let w := a+r*z
  have m : w.im = r*(1/4) := by rw [← y]; exact im_change ha
  have high := f.high (w := w) (by rw [m]; positivity) (by linarith) X
  have c : w + w.im * (-4*z) = a := by rw [m]; unfold w; push_cast; ring
  have s : (w.im:ℂ) * 4 = r := by rw [m]; push_cast; ring
  have t : pull (-4*z) 4 (pull w w.im (F X)) = pull a r (F X) := by
    rw [Expansion.comp,c,s]
  rw [← t]
  have size : ‖-4*z‖ + ‖(4:ℂ)‖ ≤ 6 := by norm_num; linarith
  refine (pull_high ((Expansion.deg ..).trans (f.poly.deg X))
    f.d_le high size i di).trans ?_
  change _ ≤ _ * (P w).mass X
  simp only [mul_assoc]
  have k := Expansion.cost_pos D 6
  have yp := f.y_pos
  gcongr
  · exact f.a_nonneg
  · exact (P _).mass_nonneg X
  · linarith


public lemma step (D : ℕ) :
    ∃ c, 0 < c ∧ c < 1 ∧
    ∀ {C : TriCat.{0}} {P : ℂ → Price C} {F d Y A r} {j : ℝ},
      Drop P F D d Y A → 0 < r → r ≤ Y → d ≤ j → Pivot P r (j : ℝ) →
      Pivot P (r/16) (d+(1-c)*(j-d) + Expansion.cost D 6 * A * (r/Y)) := by
  obtain ⟨c,cp,cs,g⟩ := center_improvement D
  refine ⟨c,cp,cs,?_⟩
  intro C P F d Y A r j f rp l dj pv
  let k := min j D
  have dk : d ≤ k := le_min dj (by exact_mod_cast f.d_le)
  have kj : k ≤ j := min_le_left ..
  have h : Pivot P r k := by
    unfold k
    rcases le_total j (D:ℝ) with t|t
    · rwa [min_eq_left t]
    · rw [min_eq_right t]; exact f.vertical.pivot r
  let E := Expansion.cost D 6 * A * (r/Y)
  have ep : 0 ≤ E := by
    have := Expansion.cost_pos D 6
    have := f.a_nonneg
    have := f.y_pos
    unfold E; positivity
  have sc := sub_nonneg.mpr cs.le
  change Pivot _ _ (_ + E)
  rcases le_total (c*(k-d)) E with t|t
  · exact h.mono (by linarith) (by nlinarith only [kj,sc,t])

  suffices Pivot P (r/16) (k - c*(k-d)) by
    intro z hz
    exact this.mono le_rfl (by nlinarith only [kj,sc,ep]) hz
  refine twist_out rp (fun _ => f.vertical.germ) ?_
  intro a ha
  obtain ⟨v,s,q⟩ := twist_input ha rp f.vertical h f.poly
  exact g dk (min_le_right ..) v q s (fun w y n X i di =>
    (high_change f ha rp l y n X i di).trans
      (mul_le_mul_of_nonneg_right t ((P _).mass_nonneg X)))

end Pivot
end OAI.NumberTheory.Langlands.Price
