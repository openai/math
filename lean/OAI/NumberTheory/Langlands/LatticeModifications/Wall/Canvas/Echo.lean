module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas.Continue
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Unravel

/-!
# Echo in full colors

The Echo of the empty-word marked state embeds in the full coefficient
space. On an injected state we give the pointwise pairing formula. In
particular, after the action of the transpose incidence, this is a finite
sum of Postmark terms, each an incidence multiplicity times the weight,
translated and averaged on J's unit subgroup.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Canvas
open AG AG.Space MeasureTheory Plaques _root_.Topology Filter

variable {R : Roster} {D : Setting R} (C : Canvas D)

/-- Point evaluation on the coefficient space. -/
def listen (d : D.D) : C.space →L[ℂ] ℂ :=
  (evalCLM d).comp C.space.subtypeL

lemma norm_listen_rep_le (d : D.D) (j : R.J) (u) :
    ‖C.listen d (C.rep j u)‖ ≤ ‖u‖ :=
  norm_apply_le u.1 _

lemma dist_listen_rep_le (d : D.D) (j : R.J) (u v) :
    dist (C.listen d (C.rep j u)) (C.listen d (C.rep j v)) ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  exact C.norm_listen_rep_le ..

lemma listen_rep_continuous (d : D.D) (u) :
    Continuous (fun j => C.listen d (C.rep j u)) := by
  rw [continuous_iff_continuousAt]
  intro j
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨v, hv⟩ := C.dense.exists_dist_lt u (half_pos he)
  filter_upwards [((IsLocallyConstant.iff_eventually_eq _).mp (D.wtRep_lc v)) j] with i hi
  have h : C.listen d (C.rep i (C.inc v)) = C.listen d (C.rep j (C.inc v)) := by
    rw [rep_inc, rep_inc, hi]
  refine (dist_triangle _ (C.listen d (C.rep i (C.inc v))) _).trans_lt ?_
  rw [← add_halves ε]
  apply add_lt_add
  · exact (C.dist_listen_rep_le d i u _).trans_lt hv
  · rw [h, dist_comm]
    exact (C.dist_listen_rep_le d j u _).trans_lt hv

/-- Unit-subgroup average of the evaluation. -/
def hum (d : D.D) (u) :=
  ∫ j in (J.unit R.p R.k R.n R.σ : Set _), C.listen d (C.rep j u) ∂(J.haar ..)

variable [J.Valid R.p R.k R.n R.σ]

lemma integrableOn_listen (d : D.D) (u) :
    IntegrableOn (fun j => C.listen d (C.rep j u))
      (J.unit R.p R.k R.n R.σ : Set _) (J.haar ..) :=
  (C.listen_rep_continuous d u).continuousOn.integrableOn_compact J.Valid.co.isCompact

lemma norm_hum_le (d : D.D) (u) : ‖C.hum d u‖ ≤ ‖u‖ := by
  refine (norm_setIntegral_le_of_norm_le_const (by simp [J.Valid.one])
    (fun j _ => C.norm_listen_rep_le d j u)).trans ?_
  simp [measureReal_def, J.Valid.one]

lemma hum_continuous (d : D.D) : Continuous (C.hum d) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds u hε] with v hv
  suffices dist (C.hum d v) (C.hum d u) ≤ dist v u from this.trans_lt hv
  rw [dist_eq_norm, dist_eq_norm]
  unfold hum
  rw [← integral_sub (C.integrableOn_listen d v) (C.integrableOn_listen d u)]
  simp_rw [← map_sub]
  exact C.norm_hum_le ..

variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)] [MarkProper R.p R.k R.n R.E]
    [ChowPointAPI R.k]
    [Orientation R.k] [FlatBasic R.k] [CycleAPI R.k] [PostmarkAPI R.p R.k R.n R.E]


omit [J.Valid R.p R.k R.n R.σ] in
lemma inject_vacuum {a : ℕ} [Fintype (Postmark R.p R.k R.n R.σ a)]
    (x : Op (bounded R.p R.k R.σ [] a).toPt) (u)
    (j : Postmark R.p R.k R.n R.σ a → R.J)
    (hj : ∀ z, Postmark.Seal z (j z)) :
    MarkCH.inject C.rep x u =
      ∑ z, (Postmark.weight z x : ℂ) • MarkCH.std C.rep (C.rep (j z)⁻¹ u) := by
  conv_lhs => rw [← Postmark.sum_atom x]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, LinearMap.smul_apply, MarkCH.inject_atom _ (hj z), Rat.cast_smul_eq_qsmul]

lemma hum_inc (d : D.D) (u) :
    C.hum d (C.inc u) =
      (smooth D).listen d (MarkCH.echo D.wtRep (MarkCH.std D.wtRep u)) :=
  (MarkCH.echo_std_integral D.wtRep D.wtRep_lc ((smooth D).listen d).toLinearMap u).symm

lemma echo_std_continuous :
    Continuous (fun u => MarkCH.echo D.wtRep (MarkCH.std D.wtRep u)) := by
  let f := MarkCH.echo D.wtRep ∘ₗ MarkCH.std D.wtRep
  have h : ∀ u, ‖f u‖ ≤ 1 * ‖u‖ := by
    intro u
    rw [one_mul]
    refine Plaques.norm_le (f := (f u).1) (norm_nonneg _) fun d => ?_
    change ‖(smooth D).listen d (MarkCH.echo D.wtRep _)‖ ≤ _
    rw [← hum_inc (smooth D)]
    exact (smooth D).norm_hum_le d u
  exact (f.mkContinuous 1 h).continuous

lemma regular_echo : Regular (MarkCH.echo D.wtRep) := by
  intro a x
  have : Finite (Postmark R.p R.k R.n R.σ a) := PostmarkAPI.finite ..
  let := Fintype.ofFinite (Postmark R.p R.k R.n R.σ a)
  choose j hj using fun z : Postmark R.p R.k R.n R.σ a => PostmarkAPI.exists_seal z
  change Continuous (fun u => MarkCH.echo (smooth D).rep
    (MarkCH.inject (smooth D).rep x u))
  simp_rw [inject_vacuum _ x _ j hj, map_sum, map_smul]
  refine continuous_finsetSum _ fun z _ => ?_
  exact (continuous_const (y := (z.weight x : ℂ))).smul ((echo_std_continuous (D := D)).comp
    ((smooth D).use (j z)⁻¹).continuous)

lemma continues_echo :
    C.Continues ((full D).inc.toLinearMap ∘ₗ MarkCH.echo D.wtRep) C.echo := by
  have : CompleteSpace (full D).space :=
    D.plaques.simple.isClosed_topologicalClosure.completeSpace_coe
  exact C.continues (fun x => (full D).inc.continuous.comp (regular_echo x))

lemma echo_smooth :
    (smooth D).echo = (full D).inc.toLinearMap ∘ₗ MarkCH.echo D.wtRep :=
  (smooth D).continues_echo.unique
    (Regular.continues_smooth (smooth D).continues_echo.regular)


lemma listen_echo_std (d : D.D) (u) :
    (full D).listen d (C.echo (MarkCH.std C.rep u)) = C.hum d u := by
  rw [← MarkCH.inject_atom_std (a := 0)]
  induction u using C.dense.induction_on with
  | hp =>
    exact isClosed_eq (((full D).listen d).continuous.comp (C.continues_echo.continuous _))
      (C.hum_continuous _)
  | ih =>
    rw [C.continues_echo.inject, MarkCH.inject_atom_std, C.hum_inc]
    rfl


/-- Pointwise center pairing readout. Each Postmark term has its incidence degree
and the translated coefficient, averaged over the volume-one unit subgroup. In
`hum`, if the integration variable is `g`, this reads the coefficient at `d`
right-translated by the weight diagonal of `g * (j z)⁻¹`.

Use `PostmarkAPI.finite` and `PostmarkAPI.exists_seal` to discharge enumeration
and lift hypotheses. The formula works for *any* choices. -/
lemma pairing [MarkActionLaws R.p R.k R.n R.E]
    {w : List (Step R.n R.E)} (m : Corr R.p R.k w [])
    {a : ℕ} [Fintype (Postmark R.p R.k R.n R.σ a)]
    (x : Op (bounded R.p R.k R.σ w a).toPt) (u)
    (j : Postmark R.p R.k R.n R.σ a → R.J)
    (hj : ∀ z, Postmark.Seal z (j z)) (d : D.D) :
    (C.echo (MarkCH.act C.rep m (MarkCH.inject C.rep x u))).val d =
      ∑ z, (Postmark.weight z (bounded.act m x) : ℂ) * C.hum d (C.rep (j z)⁻¹ u) := by
  change (full D).listen d _ = _
  rw [MarkCH.act_inject, C.inject_vacuum _ _ j hj, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, map_smul, C.listen_echo_std, smul_eq_mul]

end Canvas
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
