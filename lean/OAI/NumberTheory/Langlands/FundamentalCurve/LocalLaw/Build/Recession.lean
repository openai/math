module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Valid

/-!
# Price-pay slopes under scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


open Filter Set Topology

/-- Subadditive function with linear bound. -/
structure Scalable (f : ℝ → ℝ) : Prop where
  nonneg (x) : 0 ≤ f x
  upper : ∃ C, 0 ≤ C ∧ ∀ x, 0 ≤ x → f x ≤ x * C
  add ⦃x y⦄ : 0 ≤ x → 0 ≤ y → f (x+y) ≤ f x + f y

namespace Scalable

variable {f : ℝ → ℝ} (h : Scalable f)
include h

theorem linear_majorant {y} (hy : 0 < y) :
    ∃ K, ∀ x, 0 ≤ x → f x ≤ x * (f y/y) + K := by
  obtain ⟨C,c,p⟩ := h.upper
  refine ⟨y*C,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (x/y)
  rw [div_lt_iff₀ hy] at hn
  induction n generalizing x with
  | zero => simp at hn; exact False.elim ((not_lt_of_ge hx) hn)
  | succ n ih =>
    push_cast at hn
    rcases le_total x y with u | u
    · exact (p x hx).trans ((mul_le_mul_of_nonneg_right u c).trans
        (le_add_of_nonneg_left (mul_nonneg hx (div_nonneg (h.nonneg _) hy.le))))
    have v := sub_nonneg.mpr u
    have w := h.add v hy.le
    rw [sub_add_cancel] at w
    apply w.trans
    have r := ih (x-y) v (by linarith)
    rw [sub_mul, mul_div_cancel₀ _ hy.ne'] at r
    linarith

/-- Recession slope. -/
theorem slope : ∃ s, Tendsto (fun x => f x/x) atTop (𝓝 s) := by
  let T := (fun x => f x/x) '' Ioi 0
  have n : T.Nonempty := nonempty_Ioi.image _
  have b : BddBelow T :=
    ⟨0, by rintro _ ⟨y,hy,rfl⟩; exact div_nonneg (h.nonneg y) (le_of_lt hy)⟩
  refine ⟨sInf T,tendsto_order.2 ⟨fun _ u => ?_,fun a u => ?_⟩⟩
  · exact (eventually_gt_atTop 0).mono fun x hx => u.trans_le (csInf_le b ⟨x,hx,rfl⟩)
  · obtain ⟨_,⟨y,hy,rfl⟩,v⟩ := exists_lt_of_csInf_lt n u
    obtain ⟨K,k⟩ := h.linear_majorant hy
    filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (K/(a-f y/y))] with x hx g
    rw [div_lt_iff₀ (sub_pos.mpr v)] at g
    exact (div_lt_iff₀ hx).mpr ((k x hx.le).trans_lt (by linarith))

theorem homogeneous {m : ℝ} (hm : 1 < m)
    (s : ∀ x, 0 < x → f (m*x) = m*f x) :
    ∀ x, 0 ≤ x → f x = x*f 1 := by
  obtain ⟨a,r⟩ := h.slope
  have mp := zero_lt_one.trans hm
  have k (x) (hx : 0 < x) : f x = x*a := by
    have e (n : ℕ) : f (m^n*x) = m^n * f x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',mul_assoc,s _ (by positivity),ih,mul_assoc]
    have t := r.comp ((tendsto_pow_atTop_atTop_of_one_lt hm).atTop_mul_const hx)
    have : a = f x/x := tendsto_nhds_unique t (tendsto_const_nhds.congr fun n => by
      rw [Function.comp_apply,e,mul_div_mul_left _ _ (pow_ne_zero _ mp.ne')])
    rw [this, mul_div_cancel₀ _ hx.ne']
  intro x hx
  rw [k 1 zero_lt_one,one_mul]
  rcases hx.eq_or_lt with e | u
  · subst x
    obtain ⟨C,-,p⟩ := h.upper
    simpa using (show f 0 = 0 from le_antisymm (by simpa using p _ le_rfl) (h.nonneg _))
  exact k x u

end Scalable

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type}
variable {L : Type} [Lattice L] [Ranked L] [Window L]

theorem pay_upper (F : Clip L) (o : L) {x} (hx : 0 ≤ x) : F.pay o x ≤ x := by
  rw [F.pay_eq,sub_le_self_iff]
  exact (F.fee_zero o).symm.trans_le (F.fee_mono o hx)

theorem Valid.scalable {o : L} {A : Label D I → Clip L} (g : Valid o A)
    (p) (c : ℝ) :
    Scalable (fun x => (A (dose x p)).pay o (x*c)) where
  nonneg _ := Clip.pay_nonneg ..
  upper := ⟨|c|,abs_nonneg _,fun _ hx =>
    (Clip.pay_mono _ _ (mul_le_mul_of_nonneg_left (le_abs_self _) hx)).trans
      (pay_upper _ _ (mul_nonneg hx (abs_nonneg _)))⟩
  add _ _ hx hy := by
    rw [add_mul, (g.dose_add p hx hy).pay]
    exact pay_subadd (g.stationary _) ..

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
