module

public import OAI.NumberTheory.Langlands.FundamentalCurve.NuLaw
import OAI.NumberTheory.Langlands.Newton

/-!
# Recovering multisets from moment data
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve
open TimeGroup _root_.NumberField _root_.MeasureTheory Set

namespace Nu

open Extensions
open Complex

private theorem power_unique {A B : Multiset ℂ} (ha : 0 ∉ A) (hb : 0 ∉ B)
    (h : ∀ m : ℕ+, A.powerSum (m : ℕ) = B.powerSum (m : ℕ)) :
    A = B := by
  have rep (n k : ℕ) (hk : 0 < k) : (Multiset.replicate n (0:ℂ)).powerSum k = 0 := by
    simp [Multiset.powerSum,hk.ne']
  have he : A + Multiset.replicate B.card (0:ℂ) =
      B + Multiset.replicate A.card (0:ℂ) := by
    apply Multiset.eq_of_powerSum_eq
    · simp [add_comm]
    · intro k hk _
      rw [Multiset.add_powerSum,Multiset.add_powerSum,rep _ _ hk,rep _ _ hk]
      exact congrArg (· + 0) (h ⟨k,hk⟩)
  classical
  ext x
  by_cases hx : x = 0
  · subst x; simp [ha,hb]
  · simpa [Multiset.count_replicate,Ne.symm hx] using congrArg (Multiset.count x) he

theorem fromPowers_eq {p : ℕ+ → ℂ} {A : Multiset ℂ} (ha : 0 ∉ A)
    (h : ∀ m : ℕ+, A.powerSum (m : ℕ) = p m) :
    fromPowers p = A := by
  have hs : 0 ∉ fromPowers p ∧ ∀ m : ℕ+, (fromPowers p).powerSum (m : ℕ) = p m :=
    Classical.epsilon_spec (p := fun B : Multiset ℂ => 0 ∉ B ∧
      ∀ m : ℕ+, B.powerSum (m : ℕ) = p m) ⟨A,ha,h⟩
  exact power_unique hs.1 ha (fun m => (hs.2 m).trans (h m).symm)

private def val (A : Multiset ℂ) (x : ℝ) : ℂ :=
  (A.map (fun μ => archKernel (1/2 + μ) x)).sum

private theorem nz {x : ℝ} (hx : 0 < x) :
    1 - exp (-2 * (x : ℂ)) ≠ 0 := by
  rw [← norm_pos_iff, norm_archDen hx]
  exact archDen_pos hx

private theorem cont (A : Multiset ℂ) (x : ℝ) (hx : 0 < x) :
    ContinuousAt (val A) x := by
  induction A using Multiset.induction with
  | empty =>
    rw [show val 0 = fun _ => 0 by ext; simp [val]]
    exact continuousAt_const
  | cons a A ih =>
    rw [show val (a ::ₘ A) = fun x => archKernel (1/2 + a) x + val A x by ext; simp [val]]
    unfold archKernel
    exact ((by fun_prop : ContinuousAt _ x).div (by fun_prop) (nz hx)).add ih

private theorem val_eq {A B : Multiset ℂ} (h : radial A = radial B) {x : ℝ} (hx : 0 < x) :
    val A x = val B x := by
  have d (C : Multiset ℂ) :
      HasDerivAt (fun u => ∫ t in x..u, val C t) (val C x) x :=
    intervalIntegral.integral_hasDerivAt_right (by simp)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (cont C) x hx) (cont C x hx)
  refine (d A).unique ((d B).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hx] with y hy
  change radial A ⟨x,hx⟩ ⟨y,hy⟩ - radial A ⟨y,hy⟩ ⟨x,hx⟩ = _
  rw [h]; rfl

private def sample (x : ℝ) (μ : ℂ) : ℂ := exp (-(1/2 + μ) * x)

private theorem sampled {A B : Multiset ℂ} (h : radial A = radial B) {x : ℝ} (hx : 0 < x) :
    A.map (sample x) = B.map (sample x) := by
  apply power_unique (by simp [sample]) (by simp [sample])
  intro m
  let y := (m : ℕ) * x
  have hy : 0 < y := by unfold y; positivity
  have e (C : Multiset ℂ) :
      val C y = (C.map (sample x)).powerSum (m : ℕ) / (1 - exp (-2 * (y : ℂ))) := by
    rw [val,Multiset.powerSum,Multiset.map_map, ← Multiset.sum_map_div]
    congr 2
    funext μ
    simp only [Function.comp_apply,sample,archKernel, ← exp_nat_mul]
    rw [show -(1/2 + μ) * y = (m : ℕ) * (-(1/2 + μ) * x) by unfold y; push_cast; ring]
  have h' := val_eq h hy
  rw [e,e] at h'
  exact div_left_inj' (nz hy) |>.mp h'

private def recoverSample (x : ℝ) (z : ℂ) : ℂ :=
  -(log z / x) - 1/2

open _root_.Topology in
private theorem recover (A : Multiset ℂ) :
    ∀ᶠ x in 𝓝[>] 0, (A.map (sample x)).map (recoverSample x) = A := by
  induction A using Multiset.induction with
  | empty => simp
  | cons μ A ih =>
    have h : ContinuousAt (fun x : ℝ => (-(1/2 + μ) * x).im) 0 := by fun_prop
    filter_upwards [ih,self_mem_nhdsWithin,h.continuousWithinAt.preimage_mem_nhdsWithin
      (isOpen_Ioo.mem_nhds (s := Ioo (-Real.pi) Real.pi) (by simp [Real.pi_pos]))]
      with x he hx hm
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast (show 0 < x from hx).ne'
    rw [Multiset.map_cons,Multiset.map_cons,he]
    congr 1
    rw [recoverSample,sample,log_exp hm.1 hm.2.le,mul_div_cancel_right₀ _ hx']
    ring

theorem radial_injective : Function.Injective radial := by
  intro A B h
  obtain ⟨x,⟨ha,hb⟩,hx⟩ := (((recover A).and (recover B)).and
    (Filter.eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  rw [← ha, ← hb,sampled h hx]

end Nu

end OAI.NumberTheory.Langlands.FundamentalCurve
