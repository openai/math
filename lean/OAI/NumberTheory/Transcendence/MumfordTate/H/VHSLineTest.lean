module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSAction
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSSliceSpec
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-!
# Line tests for periods and kernel

Horizontal on lines implies horizontal (complex finite-dimensional). Continuity thanks to
the disc principle, then separate analyticity in flag charts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {M : Model V}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {x : E} {F : E → Flag M} {W : Submodule ℂ E}

omit [FiniteDimensional ℂ E] in
theorem LineAt.continuousAt (h : ∀ᶠ y in 𝓝 x, LineAt F y) : ContinuousAt F x := by
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  intro U hU
  change F ⁻¹' U ∈ 𝓝 x
  obtain ⟨δ,hδ,hG⟩ := Flag.radius E hU
  exact mem_of_superset (Metric.closedBall_mem_nhds _ (mul_pos hR hδ))
    (fun y hy => hG F x R rfl h y hy)

theorem LineAt.horizontal (h : ∀ᶠ y in 𝓝 x, LineAt F y) : HAt F x := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ _
  have hc := LineAt.continuousAt h
  have ha (i) : AnalyticAt ℂ (fun y => (F x).graph (F y) i) x := by
    apply Analytic.analyticAt_of_lines
    filter_upwards [h.eventually_nhds, hc.eventually (F x).hood_mem_nhds] with y hy hh
    constructor
    · exact (Flag.continuousAt_graph hh i).comp (LineAt.continuousAt hy)
    · intro v
      exact (Horizontal.analyticAt_graph (F := fun t : ℂ => F (y + t • v))
        (hy.self_of_nhds v) (B := F x) (by simpa using! hh) i).differentiableAt
  refine horizontal_of_graph hc ha (fun i v a => ?_)
  have hd : AnalyticAt ℂ (fun y => (F x).graph (F y) i v) x :=
    ((ContinuousLinearMap.apply ℂ V v).analyticAt _).comp (ha i)
  rw [← hd.differentiableAt.lineDeriv_eq_fderiv]
  have he := Horizontal.fderiv_graph_mem (F := fun t : ℂ => F (x + t • a))
    (h.self_of_nhds a) (B := F x) (by simpa using (F x).mem_hood) i v 1
  simpa only [zero_smul, add_zero] using! he

omit [FiniteDimensional ℂ E] in
theorem Horizontal.ker_line (h : HAt F x) (d : E) :
    1 ∈ ker (fun t : ℂ => F (x + t • d)) 0 ↔ d ∈ ker F x := by
  have h0 := (F x).mem_hood
  have hl : HAt (fun t : ℂ => F (x + t • d)) 0 := Horizontal.lineAt h d
  unfold ker
  rw [hl.invisible_iff (B := F x) (by simpa), h.invisible_iff h0,
    ← (h.analyticAt_chart h0).differentiableAt.lineDeriv_eq_fderiv]
  rfl

omit [FiniteDimensional ℂ E] in
private theorem tendsto_line (x d : E) :
    Tendsto (fun t : ℂ => x + t • d) (𝓝 0) (𝓝 x) := by
  simpa using! ((continuous_const (y := x)).add
    (continuous_id'.smul (continuous_const (y := d)))).tendsto (0 : ℂ)

theorem LineTest.flagify {f : E → Fil V}
    (h : ∀ᶠ y in 𝓝 x, LineTest M f y)
    (torelli : InvisibleLe f x W) :
    ∃ F : E → Flag M, (∀ᶠ y in 𝓝 x, f y = (F y).fil ∧ HAt F y) ∧ ker F x ≤ W := by
  obtain ⟨F,he⟩ := Model.flagify (h.mono (fun _ hy => hy.1))
  have hl : ∀ᶠ y in 𝓝 x, LineAt F y := by
    filter_upwards [h, he.eventuallyEq_nhds] with y hy he d
    exact (hy.2 d).congr (he.comp_tendsto (tendsto_line y d))
  refine ⟨F, he.and (hl.eventually_nhds.mono (fun _ hy => LineAt.horizontal hy)), ?_⟩
  intro d hd
  have hlin := ((LineAt.horizontal hl).ker_line d).mpr hd
  apply torelli d
  rw [invisible_congr (show (fun t : ℂ => f (x + t • d)) =ᶠ[𝓝 0]
      (fun t => (F (x + t • d)).fil) from he.comp_tendsto (tendsto_line x d))]
  exact hlin

theorem LineTest.line_sub {f : E → Fil V}
    (h : ∀ᶠ y in 𝓝 x, LineTest M f y)
    (torelli : InvisibleLe f x W)
    (d e : E) (agree : ∀ᶠ t : ℂ in 𝓝 0, f (x + t • d) = f (x + t • e)) :
    d - e ∈ W := by
  obtain ⟨F, hF, hw⟩ := LineTest.flagify h torelli
  have hh := hF.self_of_nhds.2
  refine hw ((hh.invisible_iff (F x).mem_hood _).mpr ?_)
  have diff := (hh.analyticAt_chart (F x).mem_hood).differentiableAt
  rw [map_sub, sub_eq_zero, ← diff.lineDeriv_eq_fderiv, ← diff.lineDeriv_eq_fderiv]
  unfold lineDeriv
  apply EventuallyEq.deriv_eq
  filter_upwards [agree, (tendsto_line x d).eventually hF, (tendsto_line x e).eventually hF]
    with t he hu hv
  exact congrArg (F x).chart (Flag.ext (hu.1.symm.trans (he.trans hv.1)))

omit [FiniteDimensional ℂ V] in
theorem Flag.obs_eq_of_mem {G H : Flag M} {β : Fil V}
    (h : β ∈ G.obs) (k : β ∈ H.obs) : G.obs = H.obs := by
  obtain ⟨g, hg⟩ := (G.mem_obs_iff _).mp h
  obtain ⟨i, hi⟩ := (H.mem_obs_iff _).mp k
  rw [← G.obs_smul g, ← H.obs_smul i, Flag.ext (hg.trans hi.symm)]

namespace Model

/-- Local observation rule with specified constraint on the infinitesimal kernel. -/
def Bound (M : Model V) (obs : E → Set (Fil V)) (x : E) (W : Submodule ℂ E) : Prop :=
  (∀ᶠ y in 𝓝 x, obs y = ∅) ∨
    ∃ F : E → Flag M, (∀ᶠ y in 𝓝 x, Branch obs F y) ∧ ker F x ≤ W

variable {obs : E → Set (Fil V)}

theorem bound_of_test (h :
    (∀ᶠ y in 𝓝 x, obs y = ∅) ∨
    ∃ f, (∀ᶠ y in 𝓝 x, LineTest M f y ∧ obs y = M.orbit (f y)) ∧ InvisibleLe f x W) :
    M.Bound obs x W := by
  rcases h with h | ⟨f,h,hk⟩
  · exact Or.inl h
  obtain ⟨F,hF,k⟩ := LineTest.flagify (h.mono (fun _ hy => hy.1)) hk
  refine Or.inr ⟨F, ?_, k⟩
  filter_upwards [h,hF] with y hy hF
  exact ⟨hF.2, hy.2.trans (congrArg M.orbit hF.1)⟩

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] {t : D} {p : D → E}

omit [FiniteDimensional ℂ E] in
/-- Moving within the given fiber forces the tangent constraint. -/
theorem Bound.tangent (h : M.Bound obs (p t) W) (hp : AnalyticAt ℂ p t)
    {β : Fil V} (hb : ∀ᶠ s in 𝓝 t, β ∈ obs (p s)) (d : D) :
    fderiv ℂ p t d ∈ W := by
  have bt := hb.self_of_nhds
  rcases h with h | ⟨F,hF,k⟩
  · rw [h.self_of_nhds] at bt; exact bt.elim
  obtain ⟨hor, eqn⟩ := hF.self_of_nhds
  rw [eqn] at bt
  let B := F (p t)
  have he : (fun s => B.chart (F (p s))) =ᶠ[𝓝 t] (fun _ => B.chart B) := by
    filter_upwards [hb, hp.continuousAt.eventually hF,
      (hor.continuousAt.comp hp.continuousAt).eventually B.eventually_isolated]
      with s bs hs hi
    rw [hs.2] at bs
    exact congrArg B.chart (hi (Flag.obs_eq_of_mem bs bt))
  apply k
  apply (hor.invisible_comp hp d).mp
  apply ((hor.comp hp).invisible_iff B.mem_hood d).mpr
  rw [he.fderiv_eq, fderiv_fun_const]
  rfl

omit [FiniteDimensional ℂ V] in
/-- Infinitesimal Torelli on a transversal. -/
theorem Bound.varAt {inj : Prop} (h : M.Bound obs (p t) W)
    (hp : AnalyticAt ℂ p t)
    (hi : inj → ∀ d, fderiv ℂ p t d ∈ W → d = 0) :
    M.VarAt (obs ∘ p) t inj := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ _
  rw [varAt_iff]
  rcases h with h | ⟨F,hF,k⟩
  · exact Or.inl (hp.continuousAt.eventually h)
  refine Or.inr ⟨F ∘ p, ?_, ?_⟩
  · filter_upwards [hp.continuousAt.eventually hF, hp.eventually_analyticAt]
      with s hs ha
    exact ⟨hs.1.comp ha, hs.2⟩
  · exact fun g => le_bot_iff.mp fun d hd =>
      (Submodule.mem_bot _).mpr (hi g d (k (maps_invisible hp hd)))

end Model

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
