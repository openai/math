module
public import OAI.Yamabe.Boundary.JetPeriodization
public import OAI.Yamabe.Boundary.JetDef
public import OAI.Yamabe.Boundary.TorusJetDefs
public import OAI.Yamabe.Sobolev.Order
import OAI.Yamabe.Boundary.TorusJetSplit
import OAI.Yamabe.Boundary.JointJetExtension
import OAI.Yamabe.Sobolev.SobolevEmbedding
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Boundary.JetLemmas

namespace OAI

/-! Linear operations on normal jets: proofs. -/

namespace Yamabe.Boundary.Jet
open Manifolds Sobolev Filter TorusJet NormalDerivatives
open scoped Real

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m i : ℕ} [HighOrder m]
  {s : Side} {f g : TorusCylinder → E}

private theorem coeff_eq_tr {a : Modes (Fin 4) E m}
    (h : f =ᶠ[nb s] a.eval ∘ periodize) (hi : i < m) :
    coeff s f i = traceCoefficient a.coef i := by
  exact funext (iteratedDerivWithin_hartleyCoefficient (three_le m) hi a (uniqueDiffOn_times s) (zero_mem_times s)
    (fun t y => f (t,y)) (eventually_nb.mp h))

private theorem coeff_eq {a : Modes (Fin 4) E m}
    (h : f =ᶠ[nb s] a.eval ∘ periodize) (hi : i < m) :
    coeff s f i = (traceL m i a).coef :=
  (coeff_eq_tr h hi).trans (coef_traceL hi a).symm

public theorem coeff_eval (s : Side) (a : Modes (Fin 4) E m) (hi : i < m) :
    coeff s (a.eval ∘ periodize) i = (TorusJet.traceL m i a).coef :=
  coeff_eq (EventuallyEq.refl _ _) hi

omit [FiniteDimensional ℝ E] [HighOrder m] in
public theorem SobolevGerm.lower (hf : SobolevGerm m s f) {m' : ℕ} [HighOrder m'] (h : m' ≤ m) :
    SobolevGerm m' s f := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨Modes.lower (Nat.cast_le.mpr h) a, ?_⟩
  rw [Modes.eval_lower]
  exact ha

public theorem SobolevGerm.synthesize_coeff_zero (hf : SobolevGerm m s f) (y : UnitAddTorus (Fin 3)) :
    synthesize (coeff s f 0) y = f (0,y) := by
  obtain ⟨a, ha⟩ := hf
  rw [coeff_eq ha (by have := high_order m; omega)]
  calc
    _ = a.eval (prependNormal 0 y) := eval_traceL_zero (three_le m) a y
    _ = f (0,y) := (at_zero ha y).symm

public theorem MatchingJets.glue_aux (h : MatchingJets m m .neg f .pos g) :
    ∃ u : TorusCylinder → E, SobolevGerm m .both u ∧ f =ᶠ[nb .neg] u ∧ g =ᶠ[nb .pos] u := by
  obtain ⟨a, ha⟩ := h.left
  obtain ⟨b, hb⟩ := h.right
  obtain ⟨w, hw₁, hw₂⟩ := exists_glue (hasJointExtension E) (three_le m) a b (by
    intro i hi
    rw [← coeff_eq_tr ha hi, ← coeff_eq_tr hb hi]
    exact h.agrees i hi)
  refine ⟨w.eval ∘ periodize, sobolevGerm_eval _ _,
    ha.trans (EventuallyEq.symm ?_), hb.trans (EventuallyEq.symm ?_)⟩
  · exact eventually_nb.mpr hw₁
  · exact eventually_nb.mpr hw₂

omit [FiniteDimensional ℝ E] in
public theorem sobolevGerm_zero (m : ℕ) [HighOrder m] (s : Side) : SobolevGerm m s
    (0 : TorusCylinder → E) := by
  refine ⟨0, Eventually.of_forall fun z => ?_⟩
  simp [Modes.eval, synthesize]

private lemma represents_add {a b : Modes (Fin 4) E m}
    (ha : f =ᶠ[nb s] a.eval ∘ periodize) (hb : g =ᶠ[nb s] b.eval ∘ periodize) :
    (fun z => f z + g z) =ᶠ[nb s] (a+b).eval ∘ periodize := by
  rw [Modes.eval_add (half_lt m)]
  exact ha.add hb

public theorem SobolevGerm.add (hf : SobolevGerm m s f) (hg : SobolevGerm m s g) :
    SobolevGerm m s (fun z => f z + g z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, represents_add ha hb⟩

public theorem SobolevGerm.coeff_add (hf : SobolevGerm m s f) (hg : SobolevGerm m s g) (hi : i < m) :
    coeff s (fun z => f z + g z) i = coeff s f i + coeff s g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  rw [coeff_eq (represents_add ha hb) hi, coeff_eq ha hi, coeff_eq hb hi, map_add, Modes.coef_add]

private lemma represents_clm {a : Modes (Fin 4) E m}
    (ha : f =ᶠ[nb s] a.eval ∘ periodize) (L : E →L[ℝ] F) :
    (fun z => L (f z)) =ᶠ[nb s] (Modes.map L a).eval ∘ periodize := by
  rw [Modes.eval_map (half_lt m)]
  exact ha.fun_comp L

public theorem SobolevGerm.clm (hf : SobolevGerm m s f) (L : E →L[ℝ] F) :
    SobolevGerm m s (fun z => L (f z)) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨_, represents_clm ha L⟩

public theorem SobolevGerm.coeff_clm (hf : SobolevGerm m s f) (L : E →L[ℝ] F) (hi : i < m) :
    coeff s (fun z => L (f z)) i = fun k => L (coeff s f i k) := by
  obtain ⟨a, ha⟩ := hf
  rw [coeff_eq_tr (represents_clm ha L) hi, coeff_eq_tr ha hi]
  exact funext (traceCoefficient_map hi a L)

private lemma step (m : ℕ) : (m : ℝ) + 1 ≤ ((m+1 : ℕ) : ℝ) := by simp

private lemma smooth_eval (a : Bulk m E) : Smooth 1 a.eval := by
  rw [smooth_via_torus_iff, smooth_iff]
  simpa only [Function.comp_def, Nat.cast_one, WithTop.coe_one] using
    Modes.contDiff_eval a (half_add_one_lt m)

public theorem SobolevGerm.eventually_sw (hf : SobolevGerm m s f) :
    ∀ᶠ z in nb s, SmoothWithin 1 f (slab s) z := by
  obtain ⟨a, ha⟩ := hf
  have hs := (smooth_eval a).comp (smooth_periodize.of_le le_top)
  filter_upwards [eventually_eventually_nb ha, slab_mem_nb s] with z he hz
  exact hs.smoothWithin.congr_of_eventuallyEq_of_mem he hz

private lemma diff_eval_axis (a : Bulk (m+1) E) (x : UnitAddTorus (Fin 4)) (j : Fin 4) :
    Manifolds.diff a.eval x (Pi.single j 1) = (Modes.derivative (step m) j a).eval x := by
  have hd : Manifolds.diff a.eval x = (Modes.spatial (step m) a).eval x := by
    rw [← torusQuotient_torusLog x, diff_at_torusQuotient]
    exact (Modes.hasFDerivAt_eval a (step m) (half_lt m) (torusLog x)).fderiv
  rw [hd, Modes.eval_spatial_axis (step m) (half_lt m)]

private lemma diff_eval_apply (a : Bulk (m+1) E) (x : UnitAddTorus (Fin 4)) (w : Fin 4 → ℝ) :
    Manifolds.diff a.eval x w = (∑ j, w j • Modes.derivative (step m) j a).eval x := by
  have hw : w = ∑ j, w j • (Pi.single j 1 : Fin 4 → ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [← Modes.evalAt_apply (half_lt m) x (∑ j, w j • Modes.derivative (step m) j a)]
  simp only [map_sum, map_smul, diff_eval_axis, Modes.evalAt_apply]

private lemma diff_eval_periodize (a : Bulk (m+1) E) {z : TorusCylinder} (hz : z ∈ slab s)
    (r : ℝ) (v : Fin 3 → ℝ) :
    diffWithin (a.eval ∘ periodize) (slab s) z (r,v) =
      (∑ j, (@Fin.cons 3 (fun _ => ℝ) r v j) • Modes.derivative (step m) j a).eval (periodize z) := by
  have hc : SmoothAt 1 periodize z := (smooth_periodize.of_le le_top) z
  have ha : SmoothAt 1 a.eval (periodize z) := smooth_eval a _
  rw [diffWithin_eq_diff hz (ud_slab s) (ha.comp hc), diff_comp ha hc,
    ContinuousLinearMap.comp_apply, diff_periodize, diff_eval_apply]

private lemma represents_dn {a : Bulk (m+1) E}
    (ha : f =ᶠ[nb s] a.eval ∘ periodize) :
    dn s f =ᶠ[nb s] (Modes.derivative (step m) 0 a).eval ∘ periodize := by
  filter_upwards [diffWithin_congr ha, slab_mem_nb s] with z he hz
  rw [dn, he, diff_eval_periodize a hz]
  rw [Fin.sum_univ_succ]
  simp

private lemma represents_dt {a : Bulk (m+1) E}
    (ha : f =ᶠ[nb s] a.eval ∘ periodize) (v : Fin 3 → ℝ) :
    dt s f v =ᶠ[nb s] (∑ j : Fin 3, v j • Modes.derivative (step m) j.succ a).eval ∘ periodize := by
  filter_upwards [diffWithin_congr ha, slab_mem_nb s] with z he hz
  rw [dt, he, diff_eval_periodize a hz]
  rw [Fin.sum_univ_succ]
  simp

public theorem SobolevGerm.dn (hf : SobolevGerm (m+1) s f) :
    SobolevGerm m s (Boundary.dn s f) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨_, represents_dn ha⟩

public theorem SobolevGerm.coeff_dn (hf : SobolevGerm (m+1) s f) (hi : i < m) :
    coeff s (Boundary.dn s f) i = coeff s f (i+1) := by
  obtain ⟨a, ha⟩ := hf
  have hi' := Nat.succ_lt_succ hi
  rw [coeff_eq_tr (represents_dn ha) hi, coeff_eq_tr ha hi']
  exact traceCoefficient_der_normal hi' a (step m)

public theorem SobolevGerm.dt (hf : SobolevGerm (m+1) s f) (v : Fin 3 → ℝ) :
    SobolevGerm m s (Boundary.dt s f v) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨_, represents_dt ha v⟩

public theorem SobolevGerm.coeff_dt (hf : SobolevGerm (m+1) s f) (v : Fin 3 → ℝ) (hi : i < m) :
    coeff s (Boundary.dt s f v) i = fun k : Fin 3 → ℤ =>
      (∑ j, v j * (-(2 * π * (k j : ℝ)))) • coeff s f i (-k) := by
  obtain ⟨a, ha⟩ := hf
  funext k
  rw [coeff_eq (represents_dt ha v) hi, coeff_eq_tr ha (Nat.lt_succ_of_lt hi),
    map_sum, Modes.coef_sum, Finset.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Modes.coef_smul, Pi.smul_apply, coef_traceL hi,
    traceCoefficient_der_tangent (Nat.succ_lt_succ hi), smul_smul]

end Yamabe.Boundary.Jet

end OAI

namespace OAI

/-! Linear operations on normal jets. -/

namespace Yamabe.Boundary.Jet

public section

open Manifolds Sobolev Filter
open scoped Real

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m i : ℕ} [HighOrder m]
  {s : Side} {f g : TorusCylinder → E}

/-- If full jets match, both germs come from a single H^m germ across the seam. -/
theorem MatchingJets.glue (h : MatchingJets m m .neg f .pos g) :
    ∃ u : TorusCylinder → E, SobolevGerm m .both u ∧ f =ᶠ[nb .neg] u ∧ g =ᶠ[nb .pos] u :=
  h.glue_aux

end

end Yamabe.Boundary.Jet

end OAI
