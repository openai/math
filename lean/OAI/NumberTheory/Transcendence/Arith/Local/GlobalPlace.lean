module

public import OAI.NumberTheory.Transcendence.Arith.Local.Place

/-! # Places of the algebraic closure

When working at p-adic places of the algebraic closure, we usually use
embeddings. Here we make explicit the relation with normalized
absolute values, decomposition and inertia groups.

Normalization: value `1/p` at `p`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

variable {p : ℕ} [Fact p.Prime]

/-- All places of the algebraic closure above p arise from embeddings. -/
theorem exists_emb_abv {w : AbsoluteValue qbar ℝ} (hw : IsNonarchimedean w)
    (hp : w p = (p : ℝ)⁻¹) :
    ∃ ι : qbar →+* Qpbar p, ∀ x, w x = ‖ι x‖ := by
  let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let s (x : qbar) : Set GQ := {σ | w x = ‖ι (σ x)‖}
  suffices (Set.univ ∩ ⋂ x, s x).Nonempty by
    obtain ⟨σ,-,hσ⟩ := this
    exact ⟨ι.comp σ.toRingHom, Set.mem_iInter.mp hσ⟩
  apply isCompact_univ.inter_iInter_nonempty
  · intro x
    apply isClosed_eq continuous_const
    exact continuous_iff_continuousAt.mpr fun σ =>
      continuousAt_const (y := ‖ι (σ x)‖) |>.congr <| by
        filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ]
          with τ hτ using (congrArg (fun z => ‖ι z‖) hτ.symm)
  intro t
  let B := adjoin ℚ (t : Set qbar)
  have : FiniteDimensional ℚ B :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField B := NumberField.of_module_finite ℚ B
  let f := B.val.toRingHom
  let wB := w.comp f.injective
  have hwB : IsNonarchimedean wB := by
    intro x y
    change w (f (x+y)) ≤ max (w (f x)) (w (f y))
    rw [map_add]; apply hw
  have hpB : wB p = (p : ℝ)⁻¹ := by
    change w (f p) = (p : ℝ)⁻¹
    rw [map_natCast]; exact hp
  obtain ⟨v,hv⟩ := PPlace.exists_abv_eq hwB Fact.out hpB
  let := v.embedding.toAlgebra
  let g : qbar →ₐ[B] Qpbar p := IsAlgClosed.lift
  obtain ⟨σ,hσ⟩ := exists_gq_comp ι g.toRingHom
  refine ⟨σ, Set.mem_univ _, Set.mem_iInter₂.mpr ?_⟩
  intro x hx
  let y : B := ⟨x, subset_adjoin _ _ hx⟩
  change wB y = ‖(ι.comp σ.toRingHom) x‖
  rw [← hv, hσ, ← v.norm_embedding]
  exact congrArg norm (g.commutes y).symm

variable (ι : qbar →+* Qpbar p)

/-- Conversely. -/
theorem exists_abv_of_emb :
    ∃ w : AbsoluteValue qbar ℝ, IsNonarchimedean w ∧ w p = (p : ℝ)⁻¹ ∧ ∀ x, w x = ‖ι x‖ := by
  refine ⟨(NormedField.toAbsoluteValue _).comp ι.injective, ?_, ?_, fun _ => rfl⟩
  · intro x y; change ‖ι (x+y)‖ ≤ _; rw [map_add]; exact IsUltrametricDist.norm_add_le_max ..
  · change ‖ι p‖ = _; rw [map_natCast]; exact norm_p p _

/-- Under `resQ` (which is injective with range exactly the
decomposition group by `resQ_injective`, `mem_range_resQ`),
inertia agrees precisely with inertia for this absolute value:
the elements of the decomposition group acting trivially on the
residue field. -/
theorem mem_inertia_iff_global (g : GQp p) :
    g ∈ inertia p ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι (resQ ι g x - x)‖ < 1 := by
  simp only [mem_inertia_iff_norm, map_sub, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        ((isometry_algHom g.toAlgHom).continuous.sub continuous_id)

end OAI.NumberTheory.Transcendence.Arith.Local
