module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Bracket

/-!
# Spanning panel directions

A palette containing a star has bounded lifts of panel axes.
Bounded inverse lengths at the center suffice; no condition on
other colors.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData
variable {Leg : Type} (c : ClockData Leg)
variable [DecidableEq c.Panel]
open Classical

/-- A jump mapping strictly to the desired panel. -/
private theorem spoke (p : c.Panel) :
    ∃ (j : c.Jump) (r : ℝ), 1 ≤ r ∧
      c.span (Pi.single j 1) = Pi.single p r := by
  have : ∃ j : c.Jump, j.1 = p ∧ (1 : ℝ) ≤ c.span (Pi.single j 1) p := by
    cases p with
    | inl i =>
      refine ⟨c.onset (.inl i),rfl,?_⟩
      rw [span_inl,Pi.single_eq_same,le_add_iff_nonneg_right,Pi.single_apply]
      split <;> norm_num
    | inr i =>
      refine ⟨⟨.inr i,(1 : Fin 2)⟩,rfl,?_⟩
      have h : (⟨.inr i,(0 : Fin 2)⟩ : c.Jump) ≠ ⟨.inr i,(1 : Fin 2)⟩ := by simp
      rw [span_inr,Pi.single_eq_same,Pi.single_eq_of_ne h,sub_zero]
  obtain ⟨j,hj,h⟩ := this
  refine ⟨j,_,h,?_⟩
  funext q
  by_cases e : q = p
  · subst q; rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne e]
  have hx (a : c.Jump) (ha : a.1 = q) : (Pi.single j 1 : c.Jump → ℝ) a = 0 :=
    Pi.single_eq_of_ne (fun (haj : a = j) => by rw [haj,hj] at ha; exact e ha.symm) _
  cases q with
  | inl => rw [span_inl,hx _ rfl,hx _ rfl,add_zero]
  | inr => rw [span_inr,hx _ rfl,hx _ rfl,sub_self]

theorem lifts_axis {C : Type} [Fintype C] (cols : C → c.Color)
    (t : c.Color) (δ : ℚ) (pos : 0 < δ)
    (hub : ∃ a, cols a = t) (ring : ∀ j, ∃ a, cols a = c.neighbor t δ j)
    {d : ℝ} (hd : 0 < d) (ht : ∀ j, d ≤ c.len t j)
    (p : c.Panel) :
    ∃ x, c.span (c.polar cols x) = Pi.single p 1 ∧ ∀ a, |x a| ≤ (d * δ)⁻¹ := by
  obtain ⟨j,r,hr,h⟩ := spoke c p
  obtain ⟨a,ha⟩ := ring j
  obtain ⟨b,hb⟩ := hub
  let e : C → ℝ := Pi.single a 1 - Pi.single b 1
  have single (i) (k) :
      c.polar cols (Pi.single i 1) k = c.len (cols i) k := by
    simp [polar_apply,Pi.single_apply,ite_mul]
  have pol : c.polar cols e = (c.len t j * δ) • Pi.single j 1 := by
    funext k
    rw [show e = _ - _ from rfl, map_sub,Pi.sub_apply,single,single,ha,hb,len_neighbor c pos.le,
      Pi.smul_apply,Pi.single_apply,smul_eq_mul]
    by_cases hk : j = k
    · subst k
      simp only [ite_true]
      ring
    rw [ite_eq_right hk, ite_eq_right (Ne.symm hk)]
    ring
  let N := (c.len t j * δ) * r
  have hp : (0:ℝ) < δ := by exact_mod_cast pos
  have np := mul_pos hd hp
  have n : d * δ ≤ N := by
    have l := mul_le_mul_of_nonneg_right (ht j) hp.le
    simpa only [mul_one] using mul_le_mul l hr zero_le_one (np.le.trans l)
  have hn : 0 < N := np.trans_le n
  refine ⟨N⁻¹ • e, ?_, ?_⟩
  · rw [map_smul,pol,map_smul,map_smul,h]
    funext q
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Pi.single_apply,Pi.single_apply]
    split
    · exact inv_mul_cancel₀ hn.ne'
    · simp
  · intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hn)]
    have : |e i| ≤ 1 := by
      dsimp [e]
      rw [Pi.single_apply,Pi.single_apply]
      split_ifs <;> norm_num
    exact (mul_le_of_le_one_right (inv_pos.mpr hn).le this).trans (inv_anti₀ np n)

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
