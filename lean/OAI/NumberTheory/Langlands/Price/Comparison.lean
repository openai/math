module

public import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.Price.MapBounded
import OAI.NumberTheory.Langlands.Price.Regular
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Secant mass comparisons

Also: closed vs strict bounds, and improvement from crude
displacement + small charge error to quantitative closeness.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology
open scoped Real

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D} {d K ε : ℝ}

lemma Sends.mass_absorb (h : P.Sends Q F d) (e : TriCat.Exact F)
    (hd : 0 ≤ d) (lt : d < 1/2) (s : ε < Real.cos (π*d))
    (z : ∀ X, ‖Q.Z (F.obj X)‖ ≤ K * P.mass X + ε * Q.mass (F.obj X)) (X) :
    (Real.cos (π*d) - ε) * Q.mass (F.obj X) ≤ K * P.mass X := by
  have c : Tendsto (fun r => Real.cos (π*(r+d))) (𝓝[>] 0) (𝓝 (Real.cos (π*d))) := by
    have h : Continuous (fun r => Real.cos (π*(r+d))) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine le_of_tendsto ((c.sub_const ε).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr lt)), c.eventually (lt_mem_nhds s)] with r pos wid cr
  change 0 < r at pos
  change r < 1/2-d at wid
  induction X using P.toCuts.induction_centered pos with
  | small p X i =>
    have j : Q.Icc (p-(r+d)) (p+(r+d)) (F.obj X) := by
      rw [← sub_sub, ← add_assoc]
      exact ⟨h.ge (P.high_ge i.1), h.low i.2⟩
    have u := (le_of_abs_le (abs_turnRe_le p (Q.Z (F.obj X)))).trans (z X)
    linarith [(Q.cos_mass_le (add_nonneg pos.le hd) (by linarith) j).trans u]
  | step _ A X B t a b =>
    rw [P.mass_split t, mul_add K]
    refine le_trans ?_ (add_le_add a b)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (Q.mass_triangle (t.ext.map e)) (sub_nonneg.mpr cr.le)

lemma Sends.mass_upper (h : P.Sends Q F d) (e : TriCat.Exact F)
    (hd : 0 ≤ d) (lt : d < 1/2) (z : ∀ X, ‖Q.Z (F.obj X)‖ ≤ K * P.mass X) (X) :
    Real.cos (π*d) * Q.mass (F.obj X) ≤ K * P.mass X := by
  have p := cos_pi_mul_pos (by rwa [abs_of_nonneg hd] : |d| < 1/2)
  simpa using h.mass_absorb e hd lt p (K := K) (by simpa) X

lemma Sends.mapBounded (h : P.Sends Q F d) (e : TriCat.Exact F)
    (hd : 0 ≤ d) (lt : d < 1/2) (z : ∀ X, ‖Q.Z (F.obj X)‖ ≤ K * P.mass X) :
    P.MapBounded Q F where
  phase := ⟨_, h⟩
  mass := by
    have p := cos_pi_mul_pos (by rwa [abs_of_nonneg hd] : |d| < 1/2)
    refine ⟨K / Real.cos (π*d), fun X => ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀' p]
    exact h.mass_upper e hd lt z X

/-- With regular source and a mass bound, even one-sided preservation of
closed lower bounds upgrades to preservation of open lower bounds. -/
lemma Regular.map_high (r : P.Regular) (e : TriCat.Exact F)
    (m : ∀ X, Q.mass (F.obj X) ≤ K * P.mass X)
    (g : ∀ ⦃p X⦄, P.Ge p X → Q.Ge (p-d) (F.obj X))
    {p X} (x : P.High p X) : Q.High (p-d) (F.obj X) := by
  rw [(Q.cut _ _).high_iff, ← Q.mass_eq_zero_iff]
  have t := r X p
  rw [ContinuousWithinAt, P.mass_of_isZero ((P.cut _ _).high_iff.mp x)] at t
  have u := (t.const_mul K).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  rw [mul_zero] at u
  refine le_antisymm (ge_of_tendsto u ?_) (Q.mass_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with q hq
  change p < q at hq
  obtain ⟨f,_,k⟩ := ((P.cut q X).ext.map e)
  have high := g (P.high_ge (P.upper_high q X)) (show p-d < q-d by linarith)
  exact (Q.mass_lower_le_cost high f).trans ((Q.cost_eq k).le.trans (m _))

lemma Sends.strict_of_regular (h : P.Sends Q F d) (e : TriCat.Exact F)
    (r : P.Regular) (m : ∀ X, Q.mass (F.obj X) ≤ K * P.mass X) :
    P.Strict Q F d :=
  ⟨fun _ _ => r.map_high e m h.ge, h.low⟩

lemma Sends.display (h : P.Sends Q F 0) (e : TriCat.Exact F)
    (r : P.Regular) (z : ∀ X, Q.Z (F.obj X) = P.Z X) : P.Display Q F := by
  have b := h.mapBounded (K := 1) e le_rfl (by norm_num) (by simpa [z] using P.norm_Z_le_mass)
  exact (h.strict_of_regular e r b.mass.choose_spec).display e z

variable {P' : Price C}

lemma Error.norm_le {W} (h : P.Error W ε) (X) :
    ‖W X‖ ≤ (1 + ε) * P.mass X := by
  rw [add_mul, one_mul, add_comm]
  exact (norm_le_norm_sub_add _ (P.Z X)).trans (add_le_add (h X) (P.norm_Z_le_mass X))

lemma Disp.mass_upper (h : P.Disp P' d) (hd : 0 ≤ d) (lt : d < 1/2)
    (z : P.Error P'.Z ε) (X) :
    Real.cos (π*d) * P'.mass X ≤ (1+ε) * P.mass X :=
  h.sends.mass_upper C.exact_id hd lt z.norm_le X

private lemma lower (h : P.Disp P' d) (hd : 0 ≤ d) (lt : d < 1/2)
    (z : P.Error P'.Z ε) (s : ε < Real.cos (π*d)) (X) :
    (Real.cos (π*d) - ε) * P.mass X ≤ P'.mass X := by
  rw [← one_mul (P'.mass X)]
  refine h.symm.sends.mass_absorb C.exact_id hd lt s (fun Y => ?_) X
  rw [one_mul, add_comm]
  refine (norm_le_norm_sub_add _ (P'.Z Y)).trans (add_le_add ?_ (P'.norm_Z_le_mass Y))
  rw [norm_sub_rev]; exact z Y

lemma Disp.close (h : P.Disp P' d) (z : P.Error P'.Z ε)
    (hε : 0 ≤ ε) (lt : ε ≤ 1/4) (room : ε < 1-d) :
    P.Close P' (4*ε) := by
  have e : ε < 1 := by linarith
  let a := Real.arcsin ε / π
  have an : 0 ≤ a := arc_nonneg hε
  have al : a < 1/2 := arc_lt e
  have au : a ≤ ε/2 := arc_le hε e.le
  have k : P.Disp P' a := h.improve_arc z hε e (by change d+a < _; linarith)
  have c : 1-ε ≤ Real.cos (π*a) := by
    unfold a
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arcsin]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have cmp (X) : (1-2*ε) * P.mass X ≤ P'.mass X :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (P.mass_nonneg X))
      (lower k an al z (by linarith) X)
  have ratio (X) : P.mass X ≤ (4*ε+1) * P'.mass X := by
    calc
      _ ≤ ((4*ε+1)*(1-2*ε)) * P.mass X :=
        le_mul_of_one_le_left (P.mass_nonneg X) (by nlinarith)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (cmp X) (by linarith)
  have exp := Real.add_one_le_exp (4*ε)
  refine ⟨by linarith, k.mono (by linarith), ?_, z.mono (by linarith),
    fun X => (ratio X).trans (mul_le_mul_of_nonneg_right exp (P'.mass_nonneg X)), ?_⟩
  · intro X
    refine le_trans ?_ (mul_le_mul_of_nonneg_right exp (P.mass_nonneg X))
    apply le_of_mul_le_mul_left _ (show 0 < Real.cos (π*a) by linarith)
    refine (k.mass_upper an al z X).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (P.mass_nonneg X)
  · intro X
    rw [norm_sub_rev]
    refine (z X).trans ((mul_le_mul_of_nonneg_left (ratio X) hε).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (P'.mass_nonneg X)

lemma eventually_error (P : Price C) (h : 0 < ε) :
    ∀ᶠ Q in 𝓝 P, P.Error Q.Z ε := by
  have t := (Real.continuous_exp.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨r,hr,le⟩ := ((eventually_mem_nhdsWithin).and (t.eventually
    (gt_mem_nhds (show Real.exp 0 < ε+1 by simpa)))).exists
  change Real.exp r < _ at le
  exact (eventually_close P hr).mono (fun _ c => c.error.mono (by linarith))

lemma tendsto_of_error {ι : Type*} {s : Filter ι} {p : ι → Price C}
    (hd : d < 1) (disp : ∀ᶠ i in s, P.Disp (p i) d)
    (z : ∀ ε > 0, ∀ᶠ i in s, P.Error (p i).Z ε) : Tendsto p s (𝓝 P) := by
  rw [tendsto_iff]
  intro b hb
  obtain ⟨ε,e,le⟩ := exists_between (lt_min
    (show 0 < b/4 by positivity) (lt_min (by norm_num : (0:ℝ) < 1/4) (sub_pos.mpr hd)))
  rw [lt_min_iff, lt_min_iff] at le
  filter_upwards [disp, z ε e] with _ h k
  exact (h.close k e.le le.2.1.le le.2.2).mono (by linarith [le.1])

end OAI.NumberTheory.Langlands.Price
