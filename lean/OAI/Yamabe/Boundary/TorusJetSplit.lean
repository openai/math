module

public import OAI.Yamabe.Boundary.TorusJetTrace
import OAI.Yamabe.Boundary.TorusJetCut
import OAI.Yamabe.Sobolev.SobolevEmbedding
import OAI.Yamabe.Sobolev.CompactEmbedding
import OAI.Yamabe.Sobolev.Product
import Mathlib.Analysis.Calculus.MeanValue

namespace OAI

/-!
# The Sobolev splice

By induction on m we construct a CLM on fields of order m. On the
subspace of fields whose full jet vanishes this operator is
multiplication by the step cutoff `q` on the normal circle.
At order 0 this uses the L² bound. Then differentiate: if the trace
value is zero it kills the Dirac term, leaving only the splice of a
derivative and a smooth multiplier term. We do this computation only
on smooth inputs, and conclude by density preserving the zero traces.
-/

noncomputable section
open Set Filter Yamabe.Sobolev Yamabe.Manifolds
open scoped Topology Real

namespace Yamabe.Boundary.TorusJet.JetVanishing

local notation "I4" => Fin 4
local notation "T4" => UnitAddTorus (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {m k : ℕ} {s : ℝ}

/-! ## Density -/

omit [FiniteDimensional ℝ E] in
private lemma dense_rapid :
    Dense {u : Modes I4 E s | RapidDecay u.coef} := by
  apply Modes.dense_exists_coef.mono
  intro a ha t
  obtain ⟨g, hg⟩ := ha t
  rw [← hg]
  exact g.mem

private def VanishesToOrder (k : ℕ) (u : Bulk m E) :=
  ∀ i < k, traceCoefficient u.coef i = 0

private lemma van_sub {u v : Bulk m E} (hk : k ≤ m) :
    VanishesToOrder k (u-v) ↔ ∀ i < k, traceCoefficient u.coef i = traceCoefficient v.coef i := by
  unfold VanishesToOrder
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [← coef_traceL (hi.trans_le hk), map_sub, Modes.coef_sub,
      coef_traceL (hi.trans_le hk), coef_traceL (hi.trans_le hk), sub_eq_zero]

private lemma approx (h : HasJointExtension E) (hk : k ≤ m)
    (u : Bulk m E) (hu : VanishesToOrder k u) :
    ∃ f : ℕ → Bulk m E, Tendsto f atTop (𝓝 u) ∧
       ∀ n, RapidDecay (f n).coef ∧ VanishesToOrder k (f n) := by
  induction k with
  | zero =>
    obtain ⟨f, hf, ht⟩ := mem_closure_iff_seq_limit.mp (dense_rapid u)
    exact ⟨f, ht, fun n => ⟨hf n, fun i hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  | succ k ih =>
    have hk' : k < m := hk
    obtain ⟨f, ht, hf⟩ := ih hk'.le (fun i hi => hu i (Nat.lt_succ_of_lt hi))
    obtain ⟨L, hL, hR⟩ := h m k hk'
    refine ⟨fun n => f n - L (traceL m k (f n)), ?_, fun n => ⟨?_, ?_⟩⟩
    · have hz : traceL m k u = 0 := by
        apply Modes.coef_injective
        rw [coef_traceL hk', hu k (Nat.lt_succ_self _), Modes.coef_zero]
      simpa [hz] using ht.sub (((L.comp (traceL m k)).continuous.tendsto u).comp ht)
    · rw [Modes.coef_sub]
      intro s
      apply WeightedSquareSummable.sub ((hf n).1 s)
      apply hR
      rw [coef_traceL hk']
      exact (hf n).1.traceCoefficient_mem _
    · rw [van_sub hk]
      intro i hi
      rw [hL _ i (hi.trans_le hk)]
      split
      · subst i
        rw [coef_traceL hk']
      · exact (hf n).2 i (by omega)

public theorem exists_approx_pair (h : HasJointExtension E) (u v : Bulk m E)
    {k : ℕ} (hk : k ≤ m) (huv : ∀ i < k, traceCoefficient u.coef i = traceCoefficient v.coef i) :
    ∃ f g : ℕ → Bulk m E, Tendsto f atTop (𝓝 u) ∧ Tendsto g atTop (𝓝 v) ∧
      ∀ n, RapidDecay (f n).coef ∧ RapidDecay (g n).coef ∧
        ∀ i < k, traceCoefficient (f n).coef i = traceCoefficient (g n).coef i := by
  obtain ⟨f, hf, hf'⟩ := approx h hk (u-v) ((van_sub hk).mpr huv)
  obtain ⟨g, hg, hg'⟩ := mem_closure_iff_seq_limit.mp (dense_rapid v)
  refine ⟨_, g, by simpa using hf.add hg', hg', fun n => ⟨?_, hg n, ?_⟩⟩
  · rw [Modes.coef_add]
    exact fun s => ((hf' n).1 s).add (hg n s)
  · rw [← van_sub hk, add_sub_cancel_right]
    exact (hf' n).2

/-! ## Smooth inputs -/

private lemma threshold : (Fintype.card I4 : ℝ) / 2 < 3 := by norm_num

private lemma smooth_ok {u : Modes I4 E s} (hu : RapidDecay u.coef) :
    Continuous u.eval ∧ hartleyCoefficient u.eval = u.coef := by
  let v : Modes I4 E 3 := ⟨_, hu 3⟩
  exact ⟨v.continuous_eval threshold, v.hartleyCoefficient_eval threshold⟩

private lemma van_eval {u : Bulk m E} (hu : RapidDecay u.coef)
    (hz : traceCoefficient u.coef 0 = 0) (x : T4) (hx : x 0 = 0) : u.eval x = 0 := by
  have h := (synthesize_traceCoefficient u hu 0 (Fin.tail x)).symm
  rw [hz, iteratedDeriv_zero, AddCircle.coe_zero, ← hx] at h
  simpa [prependNormal, synthesize] using h

private lemma lipschitz {u : Bulk m E} (hu : RapidDecay u.coef) (hz : traceCoefficient u.coef 0 = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖u.eval x‖ ≤ B * ‖x 0‖ := by
  let v : Modes I4 E (3+1) := ⟨_, hu (3+1)⟩
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((Modes.spatial le_rfl v).continuous_eval threshold).continuousOn
  refine ⟨B, (norm_nonneg _).trans (hb 0 (mem_univ _)), fun x => ?_⟩
  let y := torusLog x - Pi.single 0 (circleLog (x 0))
  have hy : torusQuotient y 0 = 0 := by simp [y, torusQuotient_apply, torusLog_apply]
  have e : v.eval (torusQuotient y) = 0 := van_eval hu hz _ hy
  have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (v.hasFDerivAt_eval le_rfl threshold x).hasFDerivWithinAt)
    (fun x _ => hb _ (mem_univ _)) (mem_univ y) (mem_univ (torusLog x))
  rwa [Function.comp_apply, Function.comp_apply, torusQuotient_torusLog, e, sub_zero,
    sub_sub_cancel, Pi.norm_single, Real.norm_eq_abs, abs_circleLog] at h

private lemma der_rapid {t : ℝ} {u : Modes I4 E s} (hu : RapidDecay u.coef)
    (hs : t + 1 ≤ s) (i : I4) :
    RapidDecay (Modes.derivative hs i u).coef ∧
      ∀ x, HasDerivAt (fun r : ℝ => u.eval (x + torusQuotient (Pi.single i r)))
        ((Modes.derivative hs i u).eval x) 0 := by
  let v t : Modes I4 E (t+1) := ⟨_, hu (t+1)⟩
  have e t : (Modes.derivative hs i u).coef = (Modes.derivative le_rfl i (v t)).coef := by
    funext n
    rw [Modes.coef_derivative, Modes.coef_derivative]
  constructor
  · intro t'
    rw [e t']
    exact Modes.mem _
  · intro x
    unfold Modes.eval
    rw [e 3]
    exact (v 3).hasDerivAt_eval le_rfl threshold x i

private lemma van_derive {u : Bulk (m+1) E} (hu : VanishesToOrder (m+1) u)
    (hs : (m:ℝ) + 1 ≤ ((m+1 : ℕ):ℝ)) (i : I4) :
    VanishesToOrder m (Modes.derivative hs i u) := by
  intro j hj
  have hj' : j + 1 < m + 1 := Nat.succ_lt_succ hj
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [traceCoefficient_der_normal hj', hu _ hj']
  · funext n
    rw [traceCoefficient_der_tangent hj', hu _ (by omega)]
    simp

/-! ## Continuous linear splice operator -/

open Cut

private lemma to_mode {u : Modes I4 E 0} (hu : RapidDecay u.coef) :
    modeOfL ⟨u.eval, (smooth_ok hu).1⟩ = u := by
  apply Modes.coef_injective
  rw [coef_modeOfL]
  exact (smooth_ok hu).2

private lemma base :
    ∃ L : Bulk 0 E →L[ℝ] Bulk 0 E,
      ∀ u, RapidDecay u.coef → (L u).coef = hartleyCoefficient (fun x => q x • u.eval x) := by
  unfold Bulk
  rw [Nat.cast_zero]
  have hd : DenseRange (modeOfL (ι := I4) (E := E)) := by
    apply dense_rapid.mono
    exact fun _ hu => ⟨_, to_mode hu⟩
  obtain ⟨L, hL⟩ := exists_base hd
  refine ⟨L, fun u hu => ?_⟩
  have h := hL ⟨u.eval, (smooth_ok hu).1⟩
  rwa [to_mode hu] at h

private lemma slope_multiplier (m : ℕ) (i : I4) :
    ∃ M : Bulk m E →L[ℝ] Bulk m E,
      ∀ u, RapidDecay u.coef → (M u).coef = hartleyCoefficient (fun x => slope i x • u.eval x) := by
  let a : Modes I4 ℝ (max 3 (m:ℝ)) := ⟨hartleyCoefficient (slope i), weightedSquareSummable_hartleyCoefficient_of_contDiff_infty
    (contDiff_slope i) _⟩
  exact ⟨Modes.bilin (ContinuousLinearMap.lsmul ℝ ℝ)
      (threshold.trans_le (le_max_left ..)) (Nat.cast_nonneg _) (le_max_right ..) a,
    fun u hu => Modes.coef_bilin _ _ _ _ (continuous_slope i) (smooth_ok hu).1
      rfl (smooth_ok hu).2.symm⟩

private lemma splice (m : ℕ) :
    ∃ L : Bulk m E →L[ℝ] Bulk m E,
      ∀ u, RapidDecay u.coef → VanishesToOrder m u →
        (L u).coef = hartleyCoefficient (fun x => q x • u.eval x) := by
  induction m with
  | zero =>
    obtain ⟨L, h⟩ := base (E := E)
    exact ⟨L, fun u hu _ => h u hu⟩
  | succ m ih =>
    obtain ⟨L, hL⟩ := ih
    choose M hM using slope_multiplier (E := E) m
    have hs := Nat.cast_succ (R := ℝ) m
    have hm : (m:ℝ) ≤ ((m+1 : ℕ):ℝ) := by rw [hs]; linarith
    let D i := L.comp (Modes.derivative hs.ge i) + (M i).comp (Modes.lower hm)
    refine ⟨(Modes.ungraph hs.le).comp
        ((L.comp (Modes.lower hm)).prod (ContinuousLinearMap.pi D)),
      fun u hu hz => ?_⟩
    let w := Modes.lower hm u
    have hw : w.coef = u.coef := Modes.coef_lower hm u
    have hr : RapidDecay w.coef := hw.symm ▸ hu
    have he : w.eval = u.eval := Modes.eval_lower hm u
    have ha : (L w).coef = hartleyCoefficient (fun x => q x • u.eval x) := by
      rw [hL w hr, he]
      intro j hj
      rw [hw]
      exact hz j (Nat.lt_succ_of_lt hj)
    refine (Modes.coef_ungraph hs.le (L w) (fun i => D i u) ?_).trans ha
    intro i k
    obtain ⟨hg, hd⟩ := der_rapid hu hs.ge i
    obtain ⟨B, hB, hb⟩ := lipschitz hu (hz 0 (Nat.succ_pos _))
    change (L (Modes.derivative hs.ge i u) + M i w).coef k = _
    rw [ha, Modes.coef_add, hL _ hg (van_derive hz hs.ge i), hM i _ hr, he]
    exact commutator (smooth_ok hu).1 (smooth_ok hg).1 i hd hB hb k

/-- Pass to all inputs by density. -/
private lemma splice_eval (h : HasJointExtension E)
    (hs : (Fintype.card I4 : ℝ) / 2 < m) (hm : 0 < m)
    (u : Bulk m E) (hu : VanishesToOrder m u) :
    ∃ z : Bulk m E, z.eval = fun x => q x • u.eval x := by
  obtain ⟨L, hL⟩ := splice (E := E) m
  obtain ⟨f, ht, hf⟩ := approx h le_rfl u hu
  refine ⟨L u, ?_⟩
  have e (n : ℕ) : (L (f n)).eval = fun x => q x • (f n).eval x :=
    Modes.eval_eq hs (continuous_cut (Modes.continuous_eval _ hs)
      (van_eval (hf n).1 ((hf n).2 0 hm))) (hL _ (hf n).1 (hf n).2)
  funext x
  let P : Bulk m E →L[ℝ] E := Modes.evalAt hs x
  rw [← Modes.evalAt_apply hs, ← Modes.evalAt_apply hs]
  refine tendsto_nhds_unique (((P.comp L).continuous.tendsto u).comp ht) ?_
  refine (((P.continuous.tendsto u).comp ht).const_smul _).congr fun n => ?_
  simp [P, e]

public theorem exists_glue (h : HasJointExtension E) (hm : 3 ≤ m) (u v : Bulk m E)
    (huv : ∀ i < m, traceCoefficient u.coef i = traceCoefficient v.coef i) :
    ∃ w : Bulk m E,
      (∀ᶠ t in 𝓝[≤] (0 : ℝ), ∀ y,
        w.eval (prependNormal ((t : ℝ) : UnitAddCircle) y) = u.eval (prependNormal ((t : ℝ) : UnitAddCircle) y)) ∧
      (∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ y,
        w.eval (prependNormal ((t : ℝ) : UnitAddCircle) y) = v.eval (prependNormal ((t : ℝ) : UnitAddCircle) y)) := by
  have hs : (Fintype.card I4 : ℝ) / 2 < m := threshold.trans_le (by exact_mod_cast hm)
  have hm' : 0 < m := by omega
  obtain ⟨z, hz⟩ := splice_eval h hs hm' (u-v) ((van_sub le_rfl).mpr huv)
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1/4 :=
    continuousAt_id.abs.eventually (gt_mem_nhds (by norm_num))
  have e (x : T4) : (z+v).eval x = q x • (u.eval x - v.eval x) + v.eval x := by
    rw [Modes.eval_add hs, Pi.add_apply, hz]
    have h' := map_sub (Modes.evalAt hs x) u v
    simp only [Modes.evalAt_apply] at h'
    rw [← h']
  refine ⟨z+v, ?_, ?_⟩
  · filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t ht' ht0 y
    rw [e, q_near ht' (Fin.cons_zero ..), ite_eq_left (show t ≤ 0 from ht0), one_smul, sub_add_cancel]
  · have ee : traceL m 0 u = traceL m 0 v := by
      apply Modes.coef_injective
      rw [coef_traceL hm', coef_traceL hm', huv 0 hm']
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t ht' ht0 y
    rw [e, q_near ht' (Fin.cons_zero ..)]
    split
    · have : t = 0 := le_antisymm (by assumption) ht0
      rw [this, AddCircle.coe_zero, one_smul, sub_add_cancel,
          ← eval_traceL_zero hm, ee, eval_traceL_zero hm]
    · rw [zero_smul, zero_add]

end Yamabe.Boundary.TorusJet.JetVanishing

end
end OAI

namespace OAI

/-!
# Gluing lemma on two sides of a seam

These consequences use a joint trace extension (`HasJointExtension E`).
-/

public section
open Set Filter Yamabe.Sobolev
open scoped Topology Real

namespace Yamabe.Boundary.TorusJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {m i : ℕ}

/-- Approximate by smooth fields, respecting equality of low jets. -/
theorem exists_approx_pair (h : HasJointExtension E) (u v : Bulk m E)
    {k : ℕ} (hk : k ≤ m) (huv : ∀ i < k, traceCoefficient u.coef i = traceCoefficient v.coef i) :
    ∃ f g : ℕ → Bulk m E, Tendsto f atTop (𝓝 u) ∧ Tendsto g atTop (𝓝 v) ∧
      ∀ n, RapidDecay (f n).coef ∧ RapidDecay (g n).coef ∧
        ∀ i < k, traceCoefficient (f n).coef i = traceCoefficient (g n).coef i :=
  JetVanishing.exists_approx_pair h u v hk huv

/-- Given equality of all jets, splice fields along the seam. -/
theorem exists_glue (h : HasJointExtension E) (hm : 3 ≤ m) (u v : Bulk m E)
    (huv : ∀ i < m, traceCoefficient u.coef i = traceCoefficient v.coef i) :
    ∃ w : Bulk m E,
      (∀ᶠ t in 𝓝[≤] (0 : ℝ), ∀ y,
        w.eval (prependNormal ((t : ℝ) : UnitAddCircle) y) = u.eval (prependNormal ((t : ℝ) : UnitAddCircle) y)) ∧
      (∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ y,
        w.eval (prependNormal ((t : ℝ) : UnitAddCircle) y) = v.eval (prependNormal ((t : ℝ) : UnitAddCircle) y)) :=
  JetVanishing.exists_glue h hm u v huv

end Yamabe.Boundary.TorusJet

end

end OAI
