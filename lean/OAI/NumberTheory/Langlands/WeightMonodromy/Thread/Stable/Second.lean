module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Stable
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Swing
import OAI.NumberTheory.Langlands.Mean.Exchange

/-!
# Jensen inequality in second order

Compensate the rank difference, apply analytic price Jensen at a
fixed experiment and gap, and pass to the second-order term by a
tightness and saturation argument.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Stable

open Filter Topology Thermal Tensor

private lemma mean_exp {α : Type} (μ : Mean α) {f : α → ℝ} (hf : HasBound f) :
    Real.exp (μ f) ≤ μ (fun a => Real.exp (f a)) := by
  obtain ⟨C,hC⟩ := hf.upper
  have tan (a : α) : Real.exp (μ f) * (f a - μ f + 1) ≤ Real.exp (f a) := by
    calc
      _ ≤ Real.exp (μ f) * Real.exp (f a - μ f) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  simpa [Mean.const_mul,Mean.add,Mean.sub] using μ.mono
    (((hf.sub (.const _)).add (.const _)).const_mul _)
    (.of_le (fun a => (Real.exp_pos _).le) (fun a => Real.exp_le_exp.mpr (hC a))) tan

variable [SheetAPI] [ScoreAPI] [ThreadAPI]
  {Ω K : Type} [TopologicalSpace Ω] [NormedField K]
  {J : JensenTest Ω} {R : Subalgebra K (Ω → K)} (ac : J.AC R)
  {T : Thermal K} (ab : ∀ i w x, (T.τ i w).abs x = ‖x‖)
  {A : Row Wires} {x : Ω → T.Raw A} (hx : Stable J R x)
  {y : T.Raw A} (hy : y.Good)

include ac ab hx hy

private lemma pos {h} (hh : h ∈ J.h) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in omega.f, ∀ w,
      0 ≤ J.source (fun a => swing x y h r i w a J.center) := by
  have : Nonempty Ω := ⟨J.center⟩
  obtain ⟨C,hC⟩ := uniform_price (y := fun _ => y) hx.ok (fun _ => hy) hr
  filter_upwards [hC] with i hi w
  let g a := (T.price (x a) y r i w).toReal
  have hg : HasBound g := .of_abs_le (fun a => (real_price (hi a w)).2)
  have e a : T.price (x a) y r i w = g a := (real_price (hi a w)).1.symm
  have le : g J.center ≤ J.source g :=
    EReal.coe_le_coe_iff.mp ((e J.center).ge.trans
      (hx.hol.price ac y r i w (ab i w) hg (fun a => (e a).le)))
  simp only [swing, Mean.const_mul, Mean.sub, Mean.const, Mean.div_const,
    J.harmonic hh, sub_self, zero_div, sub_zero]
  refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
  refine le_trans ?_ (mean_exp J.source (hg.div_const r))
  rw [Mean.div_const]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right le hr.le)

theorem second (M : Model T) :
    HasBound (fun z => dist (M.pt (x z)) (M.pt y)^2) ∧
      dist (M.pt (x J.center)) (M.pt y)^2 ≤
        J.source (fun z => dist (M.pt (x z)) (M.pt y)^2) := by
  have : Nonempty Ω := ⟨J.center⟩
  obtain ⟨h,hh,hp⟩ := hx.rank
  obtain ⟨C,hC⟩ := swing_bound hx.ok hy hp
  let d a := dist (M.pt (x a)) (M.pt y)^2
  change HasBound d ∧ d J.center ≤ J.source d
  suffices HasBound (fun a => d a/2 - d J.center/2) ∧
      0 ≤ J.source (fun a => d a/2 - d J.center/2) by
    refine ⟨(((this.1.add (.const (d J.center/2))).mul_const 2).congr
      (fun _ => by ring)), ?_⟩
    rw [Mean.sub,Mean.div_const,Mean.const] at this
    linarith [this.2]
  let r (n : ℕ) := (n:ℝ)+2
  have hr n : 0 < r n := by unfold r; positivity
  have tr : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  refine Mean.exchange (u := omega) (m := fun i => Mean.byIntegral (T.μ i))
    (f := fun n i w a => swing x y h (r n) i w a J.center)
    (g := fun n a => term M (r n) (x a) y - term M (r n) (x J.center) y)
    (C := C) ac.tight ?_ (fun n => pos ac ab hx hy hh (hr n))
    (fun n a => swing_mean hx.ok hy hp M (hr n) a _) ?_ ?_
  · intro a
    obtain ⟨S,hS,flat⟩ := hx.flat a
    refine ⟨S,hS,?_,fun w z hz ε hε => ?_⟩
    · intro b hb
      have e : M.pt (x b) = M.pt (x a) :=
        flat (.id T) M (fun _ => b) (fun _ => hb)
      simp [d,e]
    · simp only [swing_sub]
      exact tr.eventually (swing_small hx.ok hy hp w z (fun _ => a)
        (fun V M => flat V M z hz) hε)
  · intro a
    exact ((M.expansion (hx.good a) hy).sub (M.expansion (hx.good _) hy)).comp tr
  · intro n
    filter_upwards [hC (r n) (le_add_of_nonneg_left (by positivity))] with i hi
    exact fun _ _ => hi ..

omit hy in
theorem bounded (M : Model T) : HasBound (fun z => M.pt (x z)) := by
  let u : T.Raw A := 0
  obtain ⟨C,hC⟩ := (second ac ab hx (y := u) Raw.good_zero M).1.upper
  refine HasBound.of_dist_le (b := M.pt u) (C := Real.sqrt C) (fun z => ?_)
  simpa using Real.sqrt_le_sqrt (hC z)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Stable
