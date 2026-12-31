module

public import OAI.NumberTheory.Langlands.Probe.Ready
public import OAI.NumberTheory.Langlands.Price.LinearDisk.LinearAPI
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.NumberTheory.Langlands.Price.Sends.Supports
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.PhaseCore
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OAI.NumberTheory.Langlands.Probe.TraceAt
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Rise
import OAI.NumberTheory.Langlands.Price.RiseLinear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.NumberTheory.Langlands.Euler.Degree

/-!
# Vertical laws from multiaffine charges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Filter Topology

variable {ι : Type} [Fintype ι] {C D : TriCat.{0}}

/-- Multiaffine charges on a poly-upper half-plane. -/
structure Rainbow (U : (ι → ℂ) → Price C) (a b : ι → ℂ) : Prop where
  cont : ContinuousOn U upper
  charge (X) : ∃ p : MvPolynomial ι ℂ, (∀ i, p.degreeOf i ≤ 1) ∧
    ∀ x ∈ upper, (U x).Z X = p.eval (a + x * b)

namespace Rainbow

variable {U : (ι → ℂ) → Price C} {a b : ι → ℂ} (h : Rainbow U a b)

include h

open Price (uhp)

lemma diagonal_poly : Price.IsPolyOn (fun z => U (fun _ => z)) uhp (Fintype.card ι) := by
  choose p d e using h.charge
  refine ⟨fun X => Euler.line a b (p X), ?_, ?_, ?_⟩
  · exact h.cont.comp (by fun_prop) (fun _ hz _ => hz)
  · intro z hz X
    rw [e X _ (fun _ => hz), Euler.eval_line]
    rfl
  · intro X
    have s := total_le_dim (fun _ => 1) (d X)
    exact (Euler.natDegree_line_le ..).trans (by simpa [dim] using s)

open Function Polynomial

omit [Fintype ι] in
lemma axis_poly [DecidableEq ι] {x : ι → ℂ} (hx : x ∈ upper) (i) :
    Price.IsPolyOn (fun z => U (update x i z)) uhp 1 := by
  choose p d e using h.charge
  have m : Set.MapsTo (update x i) uhp upper := by
    intro z hz j
    rcases eq_or_ne j i with rfl|n
    · rw [update_self]; exact hz
    · rw [update_of_ne n]; exact hx _
  choose q k f using fun X => Euler.separate_eval (fun _ => id)
    (Euler.mem_subbox.mpr (d X)) i (a+x*b)
  refine ⟨fun Y => (q Y).comp (Polynomial.C (a i) + X * Polynomial.C (b i)), ?_, ?_, ?_⟩
  · exact h.cont.comp (by fun_prop) m
  · intro z hz X
    have w : a + update x i z * b = update (a+x*b) i (a i + z * b i) := by
      funext j
      by_cases j = i <;> simp [*]
    rw [e X _ (m hz), w, eval_comp, eval_add, eval_mul, eval_X, eval_C, eval_C]
    exact (f X _).symm
  · intro Y
    refine natDegree_comp_le.trans ?_
    have : (Polynomial.C (a i) + X * Polynomial.C (b i)).natDegree ≤ 1 :=
      (natDegree_add_le ..).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    exact (Nat.mul_le_mul (k Y) this).trans le_rfl

lemma diff (X) {x} (hx : x ∈ upper) :
    DifferentiableAt ℂ (fun x => (U x).Z X) x := by
  have p (q : MvPolynomial ι ℂ) : DifferentiableAt ℂ (fun y => q.eval (a+y*b)) x := by
    induction q using MvPolynomial.induction_on with
    | C => simp
    | add _ _ g j => simp only [map_add]; exact g.add j
    | mul_X _ _ g =>
      simp only [map_mul,MvPolynomial.eval_X]
      exact g.mul (by simp only [Pi.add_apply,Pi.mul_apply]; fun_prop)
  obtain ⟨q,_,e⟩ := h.charge X
  have t : ∀ᶠ y in 𝓝 x, ∀ i, 0 < (y i).im := eventually_all.mpr (fun i =>
    (Complex.continuous_im.comp (continuous_apply i)).continuousAt.eventually (lt_mem_nhds (hx i)))
  exact (p q).congr_of_eventuallyEq (t.mono e)

variable [Price.LinearDisk]

lemma initial : Price.Initial (fun z => U (fun _ => z)) (Fintype.card ι) := by
  classical
  intro z hz Y
  let x : ι → ℂ := fun _ => z
  have hx : x ∈ upper := fun _ => hz
  obtain ⟨g,d⟩ := h.diff Y hx
  let v (i : ι) : ι → ℂ := fun j => if j=i then 1 else 0
  have val (i) : ‖2 * (z.im : ℂ) * g (v i) + Complex.I * (U x).Z Y‖ ≤ (U x).mass Y := by
    have e : update x i z = x := update_eq_self _ _
    have b := Price.LinearDisk.initial (h.axis_poly hx i) hz Y
    simp only [e,Complex.ofReal_one,mul_one,one_mul] at b
    have t : HasDerivAt (fun w => (U (update x i w)).Z Y) (g (v i)) z := by
      exact HasFDerivAt.comp_hasDerivAt (f := update x i)
        (l := fun y => (U y).Z Y) z (by rw [e]; exact d)
        (hasDerivAt_pi.mpr (by intro j; by_cases j=i <;> simp [*,v,hasDerivAt_id',hasDerivAt_const]))
    rwa [← t.deriv]
  have t : HasDerivAt (fun w => (U (fun _ => w)).Z Y) (g (∑ i, v i)) z :=
    d.comp_hasDerivAt z (f := fun w _ => w) (hasDerivAt_pi.mpr (by intro j; simp [v,hasDerivAt_id']))
  have q := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun i _ => val i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← map_sum, Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at q
  rwa [t.deriv, Complex.ofReal_natCast, mul_assoc Complex.I]

lemma vertical : Vertical (Fintype.card ι) (fun z => U (fun _ => z)) where
  poly := h.diagonal_poly
  initial := h.initial
  rise x := by
    classical
    let f (r : ℝ) : ℂ := ⟨x,r⟩
    apply Price.Rise.diagonal (Q := fun y => U (f ∘ y))
    intro y hy i
    refine (Price.Rise.linear (h.axis_poly (x := f ∘ y) (fun i => hy i) i) x).congr ?_
    intro r _
    have : update (f ∘ y) i (f r) = f ∘ update y i r := by
      funext j
      by_cases j = i <;> simp [*]
    exact congrArg U this

end Rainbow

variable {Γ : (ι → ℤ) → C ⥤ D} {P : Price D} {V : (ι → ℂ) → Price C}

omit [Fintype ι] in
lemma Banner.rainbow (h : Banner (fun _ => 1) Γ P V)
    (a b : ι → ℂ) (bounds : ∀ x ∈ upper, a + x*b ∈ upper)
    {k : ℝ} (pos : 0 < k) :
    Rainbow (fun x => (V (a+x*b)).scale k 0) (-a) (-b) where
  cont := by
    intro x hx
    exact Price.tendsto_scale (h.continuousOn.comp
      (f := fun x => a+x*b) (by fun_prop) bounds x hx)
      tendsto_const_nhds tendsto_const_nhds pos
  charge X := by
    obtain ⟨p,d,_,e⟩ := h.charge X
    refine ⟨MvPolynomial.C (k : ℂ) * p,fun i => (MvPolynomial.degreeOf_mul_le ..).trans
      (by rw [MvPolynomial.degreeOf_C,zero_add]; exact d i),fun x hx => ?_⟩
    simp only [Price.scale_Z _ pos,e _ (bounds x hx), ray_zero,mul_one,
      _root_.map_mul,MvPolynomial.eval_C,mul_neg,neg_add]

end OAI.NumberTheory.Langlands.Probe

/-!
# Vertical laws pass along an asymptotic mesh display
-/

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Filter Topology MeasureTheory
open scoped Real

variable {C D : TriCat.{0}}

/-- Charge-exact comparison along an error tending to zero. -/
structure Mist (P : Price C) (Q : ℕ → Price D) (F : ℕ → C ⥤ D) : Prop where
  exact (n) : TriCat.Exact (F n)
  charge (n X) : (Q n).Z ((F n).obj X) = P.Z X
  sends (e : ℝ) : 0 < e → ∀ᶠ n in atTop, P.Sends (Q n) (F n) e

namespace Mist

variable {P : Price C} {Q : ℕ → Price D} {F : ℕ → C ⥤ D} (h : Mist P Q F)

lemma tail {P : Price C} {R : Price D} {X Y}
    (r : ∀ p, P.r p X ≤ R.r p Y) (p : ℝ) {d : ℝ} (pos : 0 < d) :
    d * ((R.r p Y - P.r p X) - π*d*(R.mass Y + P.mass X)) ≤
      2/π * (R.mass Y - P.mass X) := by
  let m := (R.r p Y - P.r p X) - π*d*(R.mass Y + P.mass X)
  rw [mul_sub (2/π), ← R.integral_r, ← P.integral_r, ← integral_sub
    (R.integrable_r _) (P.integrable_r _)]
  have c : d*m = ∫ _x in Set.Icc p (p+d), m := by
    rw [setIntegral_const, measureReal_def,Real.volume_Icc,add_sub_cancel_left,
      ENNReal.toReal_ofReal pos.le,smul_eq_mul]
  rw [c]
  have t := (R.integrable_r Y).sub (P.integrable_r X)
  refine (setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) t.integrableOn
    measurableSet_Icc ?_).trans (setIntegral_le_integral t
      (Eventually.of_forall (fun x => sub_nonneg.mpr (r x))))
  rintro x ⟨lo,hi⟩
  have a : |p-x| ≤ d := abs_le.mpr ⟨by linarith,by linarith⟩
  have b := (abs_le.mp (R.abs_r_sub_le p x Y)).2
  have c' := (abs_le.mp (P.abs_r_sub_le p x X)).1
  dsimp only [m, Pi.sub_apply]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a Real.pi_pos.le)
    (add_nonneg (R.mass_nonneg Y) (P.mass_nonneg X))]

include h

lemma mass (X) :
    Tendsto (fun n => (Q n).mass ((F n).obj X)) atTop (𝓝 (P.mass X)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h.sends 1 one_pos] with n s
    exact ha.trans_le (s.mass_le le_rfl (h.exact n) (h.charge n) X)
  · intro b hb
    have c : Continuous (fun d => Real.cos (π*d) * b) := by fun_prop
    have t : ∀ᶠ d in 𝓝[>] 0, P.mass X < Real.cos (π*d) * b :=
      c.continuousWithinAt.eventually (lt_mem_nhds (by simpa))
    obtain ⟨d,pos,sm,v⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds |>.and t)).exists
    change 0 < d at pos
    filter_upwards [h.sends d pos] with n s
    have a := s.mass_upper (h.exact n) pos.le sm (K := 1)
      (fun Z => by rw [h.charge,one_mul]; exact P.norm_Z_le_mass _) X
    rw [one_mul] at a
    exact (mul_lt_mul_iff_right₀ (cos_pi_mul_pos (by rwa [abs_of_pos pos]))).mp
      (a.trans_lt v)

lemma test (p) (X) :
    Tendsto (fun n => (Q n).r p ((F n).obj X)) atTop (𝓝 (P.r p X)) := by
  have k : ∀ᶠ n in atTop, ∀ q, P.r q X ≤ (Q n).r q ((F n).obj X) :=
    (h.sends 1 one_pos).mono (fun n s q => s.r_le le_rfl (h.exact n) (h.charge n) q X)
  refine tendsto_order.mpr ⟨fun _ a => k.mono (fun _ s => a.trans_le (s p)), ?_⟩
  intro b hb
  let m := P.mass X
  have c : Continuous (fun d => π*d*(m+m)) := by fun_prop
  have t : ∀ᶠ d in 𝓝[>] 0, π*d*(m+m) < b-P.r p X :=
    c.continuousWithinAt.eventually (gt_mem_nhds (by simpa))
  obtain ⟨d,pos,q⟩ := (eventually_mem_nhdsWithin.and t).exists
  change 0 < d at pos
  have v : ∀ᶠ y in 𝓝 m, 2/π*(y-m) < d*((b-P.r p X) - π*d*(y+m)) := by
    have c : Continuous (fun y => d*((b-P.r p X)-π*d*(y+m)) - 2/π*(y-m)) := by fun_prop
    refine (c.continuousAt.eventually (lt_mem_nhds (a := 0) ?_)).mono (fun _ => sub_pos.mp)
    simpa using mul_pos pos (sub_pos.mpr q)
  filter_upwards [k, (h.mass X).eventually v] with n s a
  exact sub_lt_sub_iff_right _ |>.mp (sub_lt_sub_iff_right _ |>.mp
    ((mul_lt_mul_iff_right₀ pos).mp ((tail s p pos).trans_lt a)))

end Mist

lemma Vertical.of_mist {d : ℕ} {V : ℂ → Price C} {W : ℕ → ℂ → Price D}
    (poly : Price.IsPolyOn V Price.uhp d) (w : ∀ n, Vertical d (W n))
    (F : ℕ → C ⥤ D) (mist : ∀ z ∈ Price.uhp, Mist (V z) (fun n => W n z) F) :
    Vertical d V where
  poly := poly
  initial := by
    intro z hz X
    refine ge_of_tendsto ((mist z hz |>.mass X).const_mul _) (Eventually.of_forall (fun n => ?_))
    have e : (fun t => (W n t).Z ((F n).obj X)) =ᶠ[𝓝 z] fun t => (V t).Z X :=
      (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono
        (fun t h => (mist t h).charge n X)
    rw [← e.deriv_eq, ← (mist z hz).charge n X]
    exact (w n).initial hz _
  rise x := by
    have h {s} (hs : (0:ℝ) < s) := mist ⟨x,s⟩ hs
    constructor
    · exact ((w 0).rise x).K_nonneg
    · intro s t hs st X
      exact le_of_tendsto_of_tendsto' ((h hs).mass X) ((h (hs.trans_le st)).mass X)
        (fun n => ((w n).rise x).mono hs st _)

    · intro s t hs st X
      have k := h (hs.trans_le st)
      refine ge_of_tendsto
        (((k.mass X).mul ((k.mass X).sub ((h hs).mass X))).sqrt.const_mul _)
        (Eventually.of_forall (fun n => ?_))
      rw [← k.charge n X, ← (h hs).charge n X]
      exact ((w n).rise x).charge hs st _
    · intro s t hs st p X
      have k := h (hs.trans_le st)
      exact le_of_tendsto_of_tendsto' ((k.test p X).sub ((h hs).test p X) |>.abs)
        (((k.mass X).mul ((k.mass X).sub ((h hs).mass X))).sqrt.const_mul _)
        (fun n => ((w n).rise x).test hs st p _)
    · intro s t u hs st tu X
      have ht := hs.trans_le st
      exact le_of_tendsto_of_tendsto' ((((h ht).mass X).sub ((h hs).mass X)).const_mul _)
        (((h (ht.trans_le tu)).mass X).const_mul _)
        (fun n => ((w n).rise x).speed hs st tu _)

end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe

open Filter DG

theorem verticalAPI_of_atlas [Price.Brody] [Price.RelationAPI] (h : ∀ d, Atlas d) :
    VerticalAPI where
  vertical {d A} _ {P V} v pc := by
    obtain ⟨_,hv⟩ := h d
    obtain ⟨W,w,t⟩ := hv A P pc
    let u (n : ℕ) : Zoom Unit :=
      ⟨fun _ => ((n : ℚ) + 1)⁻¹,0,fun _ => by positivity⟩
    have a (n : ℕ) : Vertical d (fun z => W ((u n).param (pt z))) := by
      have e (z : ℂ) : (u n).param (pt z) = pt (z * ((n : ℝ) + 1)) := by
        funext; simp [u,Zoom.param]
      simp_rw [e]
      simpa using t ((n : ℝ) + 1) (by positivity)
    refine Vertical.of_mist v.toView.pt_poly a (fun n => ((u n).mesh (one d) A).h)
      (fun z hz => ?_)
    have b (n) := w.from_view v.toView (u n) (z := pt z) (fun _ => hz)
    refine ⟨fun n => (b n).exact,fun n => (b n).charge,fun e pos => ?_⟩
    obtain ⟨H,_,k⟩ := slippage_small (one d) pos

    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (H / z.im))]
      with n hn
    refine (b n).strict.sends.mono (k _ (fun i => ?_))
    rw [Zoom.param_im]
    simpa [u] using ((div_le_iff₀' hz).mp (show H / z.im ≤ (n : ℝ)+1 by linarith))

end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe

theorem rainbowAPI [Price.LinearDisk] : RainbowAPI where
  vertical h a b bounds _ pos := (h.rainbow a b bounds pos).vertical

end OAI.NumberTheory.Langlands.Probe
