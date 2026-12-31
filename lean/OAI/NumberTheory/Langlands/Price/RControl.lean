module

public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Phase control passing to fare limits

The phase-shift bounds for exact functors with a mass bound can be
tested on `r` windows by inequalities which survive pointwise limits.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology CategoryTheory
open scoped Real

/-- Window control implying phase shifts within `[-a,b]`. -/
def RControl (a b K : ℝ) (r s : ℝ → ℝ) : Prop :=
  ∀ (p : ℝ) {d : ℝ}, 0 < d → d ≤ 1/2 →
    ∀ (u : Finset ℝ),
    (∀ x ∈ Set.Icc (p-b) (p+1+a), ∃ q ∈ u, q+2*d ≤ x ∧ x ≤ q+1-2*d) →
    Real.sin (π*d) * s p ≤ K * ∑ q ∈ u, r q

variable {a b K d : ℝ} {r s : ℝ → ℝ}

theorem RControl.smul (h : RControl a b K r s) {c : ℝ} (hc : 0 ≤ c) :
    RControl a b K (c • r) (c • s) := by
  intros p d hd hd' u hu
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_left_comm, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (h p hd hd' u hu) hc

theorem RControl.lim {ι : Type*} {l : Filter ι} [l.NeBot] {R S : ι → ℝ → ℝ}
    (hr : Tendsto R l (𝓝 r)) (hs : Tendsto S l (𝓝 s))
    (h : ∀ᶠ i in l, RControl a b K (R i) (S i)) :
    RControl a b K r s := by
  intro p d hd hd' u hu
  apply le_of_tendsto_of_tendsto
    ((tendsto_pi_nhds.mp hs p).const_mul _)
    ((tendsto_finsetSum u fun q _ => tendsto_pi_nhds.mp hr q).const_mul K)
  filter_upwards [h] with i hi
  exact hi p hd hd' u hu

private theorem sin_pos (hd : 0 < d) (hd' : d ≤ 1/2) : 0 < Real.sin (π*d) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (mul_lt_of_lt_one_right Real.pi_pos (by linarith))

private theorem RControl.eq_zero (h : RControl a b K r s) {p : ℝ} (hs : 0 ≤ s p)
    (hd : 0 < d) (hd' : d ≤ 1/2)
    (cover : ∀ x ∈ Set.Icc (p-b) (p+1+a), ∃ q, r q = 0 ∧ q+2*d < x ∧ x < q+1-2*d) :
    s p = 0 := by
  have hc : Set.Icc (p-b) (p+1+a) ⊆
      ⋃ q : {q // r q = 0}, Set.Ioo (q+2*d : ℝ) (q+1-2*d) := by
    intro x hx
    obtain ⟨q, hq, k⟩ := cover x hx
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, k⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo) hc
  refine le_antisymm (le_of_mul_le_mul_left ?_ (sin_pos hd hd')) hs
  refine (h p hd hd' (t.image Subtype.val) ?_).trans ?_
  · intro x hx
    obtain ⟨q, hq, h₁, h₂⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact ⟨q, Finset.mem_image_of_mem _ hq, h₁.le, h₂.le⟩
  · rw [Finset.sum_eq_zero, mul_zero, mul_zero]
    · intro q hq
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hq
      exact z.property

variable {C E : TriCat.{0}} {P : Price C} {Q : Price E} {X : C} {Y : E} {p : ℝ}

theorem RControl.low (h : RControl a b K (P.r · X) (Q.r · Y))
    (l : P.Low p X) : Q.Low (p+b) Y := by
  refine Q.low_iff_r.mpr fun q hq => ?_
  obtain ⟨d, hd, hd'⟩ := exists_between (show 0 < min (1/6) ((q-p-b)/4) from
    lt_min (by norm_num) (by linarith))
  rw [lt_min_iff] at hd'
  refine h.eq_zero (Q.r_nonneg ..) hd (by linarith) fun x hx =>
    ⟨x - 3*d, P.low_iff_r.mp l _ (by linarith [hx.1]), by linarith, by linarith⟩

theorem RControl.ge (h : RControl a b K (P.r · X) (Q.r · Y))
    (l : P.Ge p X) : Q.Ge (p-a) Y := by
  refine Q.ge_iff_r.mpr fun q hq => ?_
  obtain ⟨d, hd, hd'⟩ := exists_between (show 0 < min (1/6) ((p-a-q-1)/4) from
    lt_min (by norm_num) (by linarith))
  rw [lt_min_iff] at hd'
  refine h.eq_zero (Q.r_nonneg ..) hd (by linarith) fun x hx =>
    ⟨x - 1 + 3*d, P.ge_iff_r.mp l _ (by linarith [hx.2]), by linarith, by linarith⟩

/-- Quantitative window control by mapping narrow bands. -/
theorem rControl (P : Price C) (Q : Price E) (hab : 0 ≤ a+b) (hK : 0 ≤ K)
    {F : C ⥤ E} (hf : TriCat.Exact F)
    (ge : ∀ ⦃p X⦄, P.Ge p X → Q.Ge (p-a) (F.obj X))
    (low : ∀ ⦃p X⦄, P.Low p X → Q.Low (p+b) (F.obj X))
    (cost : ∀ X, Q.mass (F.obj X) ≤ K * P.mass X)
    (X) : RControl a b K (P.r · X) (Q.r · (F.obj X)) := by
  intro p d hd hd' u hu
  dsimp only
  induction X using P.toCuts.induction hd with
  | step q A X B t h k =>
      refine (mul_le_mul_of_nonneg_left (Q.r_triangle p (t.ext.map hf))
        (sin_pos hd hd').le).trans ?_
      rw [mul_add]
      refine (add_le_add h k).trans_eq ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => (P.r_split j t).symm)
  | small x y X xy yx band =>
      have hn : 0 ≤ K * ∑ q ∈ u, P.r q X :=
        mul_nonneg hK (Finset.sum_nonneg fun _ _ => P.r_nonneg ..)
      rcases le_total (p-b) y with l|l
      case inr =>
        rw [Q.r_low (Q.low_mono (low band.2) (by linarith)), mul_zero]
        exact hn
      rcases le_total x (p+1+a) with r|r
      case inr =>
        have H := ge (P.high_ge band.1)
        rw [Q.r_ge (fun _ u => H (by linarith)), mul_zero]
        exact hn
      let z := max (p-b) x
      have xz : x ≤ z := le_max_right ..
      have zy : z ≤ y := max_le l xy.le
      obtain ⟨q, hq, ql, qr⟩ := hu z ⟨le_max_left .., max_le (by linarith) r⟩
      refine (mul_le_mul_of_nonneg_left ((Q.r_le_mass ..).trans (cost X))
        (sin_pos hd hd').le).trans ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hK
      refine le_trans ?_ (Finset.single_le_sum (f := (P.r · X)) (fun _ _ => P.r_nonneg ..) hq)
      rw [P.r_of_icc]
      · exact P.sin_mass_le hd hd'
          ⟨P.high_ge (P.high_mono band.1 (by linarith)), P.low_mono band.2 (by linarith)⟩
      · exact ⟨P.high_ge (P.high_mono band.1 (by linarith)), P.low_mono band.2 (by linarith)⟩

end OAI.NumberTheory.Langlands.Price
