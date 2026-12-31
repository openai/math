module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Near
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Glass
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SwayCall

/-! Sharpness by bills at unbounded precision. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac
open Filter Topology
set_option autoImplicit false

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable [Degree.EnergyAPI.{0}]

abbrev Dial {X Y : C} {κ : Type} [Fintype κ] [LinearOrder κ] (g : Grading X Y κ)
    (D : Degree (Sb X)) (q : κ → ℝ) :=
  Near D (fun k => (g.cut k).ker) (fun k => (g.cut k).dom) q

lemma sharp {I : Type} {X Y : I → C} {κ : I → Type}
    [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
    {g : ∀ i, Grading (X i) (Y i) (κ i)} {D : ∀ i, Degree (Sb (X i))}
    {q : ∀ i, κ i → ℝ} {l : Filter I}
    (hr : ∀ i, len C (X i) = 1)
    (h : ∀ c, 0 < c → ∀ᶠ i in l, Dial (g i) (D i) (q i) c) :
    ∃ f : ∀ i, κ i → ℝ, Tendsto (fun i => ∑ k, f i k) l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ k, Premium (g i) (D i) k (q i k) (f i k) := by
  let f i k := invoice (D i) ((g i).cut k).ker ((g i).cut k).dom (q i k)
  have ok (c : ℝ) (hc : 0 < c) :
      ∀ᶠ i in l, (∀ k, Premium (g i) (D i) k (q i k) (f i k)) ∧
        dist (∑ k, f i k) 0 ≤ 3*c := by
    filter_upwards [h c hc] with i ⟨t,⟨r,b,e,m,_,he,z⟩,ht⟩
    have hz k := (z k).invoice_ok hc (ht k)
    refine ⟨fun k => (hz k).2.2,?_⟩
    rw [Sb.rk_top,hr] at m he
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg (fun k _ => (hz k).1))]
    refine (Finset.sum_le_sum (fun k _ => (hz k).2.1)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,m,
      ← le_sub_iff_add_le, div_le_iff₀ hc]
    exact he.trans_eq (by ring)
  exact ⟨f,Metric.tendsto_nhds.mpr (fun _ ha =>
    (ok (_ / 4) (div_pos ha (by norm_num))).mono (fun _ hi => hi.2.trans_lt (by linarith))),
    (ok 1 zero_lt_one).mono (fun _ hi => hi.1)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
