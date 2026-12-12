module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticCover
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonAtlas

import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

/-!
# Returns of comparison matrices along analytic paths

A return is an analytic continuation over a pointed algebraic locus whose end
matrix differs from the starting comparison by right multiplication. For two
matrices, the same path can be tested in the direct sum.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Set Filter _root_.Topology Matrix IntermediateField OAI.Analysis OAI.Analysis.Nash
open scoped Matrix.Norms.Elementwise

variable {ι n : Type} [Fintype ι] [DecidableEq n] [Fintype n]
variable {x : ι → ℂ} {c : (ι → ℂ) → Matrix n n ℂ} {X : RSys (aclQ x) HT n}

open MatrixAnalytic

/-- Action by analytic return on some plot into the locus. -/
def IsAnalyticReturn (x : ι → ℂ) (c : (ι → ℂ) → Matrix n n ℂ) (g : GL n ℂ) : Prop :=
  ∃ (T : Type) (_ : TopologicalSpace T) (κ : Type) (_ : Fintype κ)
    (p : T → κ → ℂ), HasAnalyticParametrizations p ∧
    ∃ (a : T → ι → ℂ) (d : T → GL n ℂ) (u v : T),
      AnalyticAlongPlots p a ∧ (∀ t, a t ∈ algLocus qbar x) ∧ a u = x ∧ a v = x ∧
      AnalyticAlongPlots p (fun t => (d t).val) ∧ Joined u v ∧
      (∀ᶠ t in 𝓝 u, (d t).val = c (a t)) ∧
      (d v).val = c x * g.val

variable {κ m : Type} [Fintype κ] [DecidableEq m] [Fintype m]

/-- Joint Mumford–Tate group, directly by blocks
(without requiring matching base fields). -/
def jointMumfordTate {K L : CF} (X : RSys K HT n) (Y : RSys L HT m) :
    Subgroup (GL n ℂ × GL m ℂ) :=
  (((X.restrict ⊤ id).sum (Y.restrict ⊤ id)).mt id).comap glSum

variable {y : κ → ℂ} {Y : RSys (aclQ y) HT m} {d : (κ → ℂ) → Matrix m m ℂ}

/-- IsAnalyticReturn with a joint plot (particularly, a joint algebraic locus condition). -/
def jointAnalyticReturns (x : ι → ℂ) (c : (ι → ℂ) → Matrix n n ℂ)
    (y : κ → ℂ) (d : (κ → ℂ) → Matrix m m ℂ) :
    Set (GL n ℂ × GL m ℂ) :=
  {a | IsAnalyticReturn (Sum.elim x y)
    (fun z => fromBlocks (c (z ∘ Sum.inl)) 0 0 (d (z ∘ Sum.inr))) (glSum a)}

section Plot

variable {T μ : Type} [TopologicalSpace T] [Fintype μ]
  {p : T → μ → ℂ} {u v : T} {a : T → ι → ℂ} {b : T → κ → ℂ}
  {g : GL n ℂ} {l : GL m ℂ}

/-- Data along a plot. -/
structure ReturnPlot (p : T → μ → ℂ) (u v : T) (a : T → ι → ℂ)
    (x : ι → ℂ) (c : (ι → ℂ) → Matrix n n ℂ) (g : GL n ℂ) : Prop where
  hol : AnalyticAlongPlots p a
  start : a u = x
  finish : a v = x
  matrix : ∃ M : T → GL n ℂ, AnalyticAlongPlots p (fun t => (M t).val) ∧
    (∀ᶠ t in 𝓝 u, (M t).val = c (a t)) ∧ (M v).val = c x * g.val

theorem ReturnPlot.constant (p : T → μ → ℂ) (u v : T) (h : ComparisonGerm x X c) :
    ReturnPlot p u v (fun _ => x) x c 1 :=
  ⟨fun _ => analyticAt_const, rfl, rfl, fun _ => X.P, fun _ => analyticAt_const,
    Eventually.of_forall fun _ => h.value.symm, by rw [h.value, Units.val_one, mul_one]⟩

theorem ReturnPlot.pair (h : ReturnPlot p u v a x c g) (k : ReturnPlot p u v b y d l)
    (hp : HasAnalyticParametrizations p) (j : Joined u v)
    (coordinates : ∀ t, Sum.elim (a t) (b t) ∈ algLocus qbar (Sum.elim x y)) :
    (g, l) ∈ jointAnalyticReturns x c y d := by
  obtain ⟨A, hA, ga, ea⟩ := h.matrix
  obtain ⟨B, hB, gb, eb⟩ := k.matrix
  refine ⟨T, inferInstance, μ, inferInstance, p, hp, _, fun t => glSum (A t, B t), u, v,
    ?_, coordinates, by rw [h.start, k.start], by rw [h.finish, k.finish], ?_, j, ?_, ?_⟩
  · intro _ _ _ _ hm
    exact analyticAt_pi_iff.mpr (Sum.rec (h.hol hm).pi_apply (k.hol hm).pi_apply)
  · exact fun hm => (hA hm).fromBlocks analyticAt_const analyticAt_const (hB hm)
  · filter_upwards [ga, gb] with t ha hb
    change fromBlocks _ _ _ _ = _
    rw [ha, hb]; rfl
  · change fromBlocks _ _ _ _ = fromBlocks _ _ _ _ * fromBlocks _ _ _ _
    rw [ea, eb, fromBlocks_multiply]
    simp

lemma ReturnPlot.pull (h : ReturnPlot p u v a x c g)
    {W ν : Type} [TopologicalSpace W] [Fintype ν] {q : W → ν → ℂ}
    {s t : W} (f : W → T) (cf : Continuous f) (hf : AnalyticAlongPlots q (p ∘ f))
    (hs : f s = u) (ht : f t = v) :
    ReturnPlot q s t (a ∘ f) x c g := by
  subst u v
  have evalComparisonPolynomial {i : Type} [Fintype i] {z : i → ℂ} {φ} (m : AnalyticPlot q z φ) :
      AnalyticPlot p z (f ∘ φ) := ⟨m.eventually_continuousAt.mono fun _ hc => cf.continuousAt.comp hc, hf m⟩
  obtain ⟨A, hA, ga, ea⟩ := h.matrix
  exact ⟨fun m => h.hol (evalComparisonPolynomial m), h.start, h.finish, A ∘ f, fun m => hA (evalComparisonPolynomial m),
    (cf.tendsto _).eventually ga, ea⟩

variable {U : Set (ι → ℂ)} {hx : x ∈ U} (M : AnalyticCover (⟨x, hx⟩ : U) c)

theorem AnalyticCover.returnPlot (γ) :
    ReturnPlot M.coordinates M.basepoint (M.loopEndpoint γ) M.coordinates x c (M.loopMatrix γ) :=
  ⟨fun m => m.analyticAt, congrArg Subtype.val M.projection_basepoint, congrArg Subtype.val (M.projection_loopEndpoint _),
    M.matrix, M.analytic, M.eventually_matrix_eq, (M.germ_mul_loopMatrix γ).symm⟩

theorem AnalyticCover.exists_jointAnalyticReturn (hp : HasAnalyticParametrizations p) (j : Joined u v)
    (k : ReturnPlot p u v b y d l)
    (ha : AnalyticAlongPlots p a) (hu : a u = x) (hv : a v = x) (mem : ∀ t, a t ∈ U)
    (coordinates : ∀ t, Sum.elim (a t) (b t) ∈ algLocus qbar (Sum.elim x y)) :
    ∃ g ∈ range M.loopMatrix, (g, l) ∈ jointAnalyticReturns x c y d := by
  let f t : U := ⟨a t, mem t⟩
  have cf : Continuous f := (hp.continuous ha).subtype_mk _
  obtain ⟨δ⟩ := j
  let η : Path (⟨x, hx⟩ : U) ⟨x, hx⟩ :=
     (δ.map cf).cast (Subtype.ext hu.symm) (Subtype.ext hv.symm)
  let γ := Path.Homotopic.Quotient.mk η
  refine ⟨_, mem_range_self γ, ?_⟩
  obtain ⟨β, hβ⟩ := M.exists_pathLift_basepoint η
  let P := FiberProduct f M.projection
  let s : P := ⟨(u, M.basepoint), (Subtype.ext hu).trans M.projection_basepoint.symm⟩
  let t : P := ⟨(v, M.loopEndpoint γ), (Subtype.ext hv).trans (M.projection_loopEndpoint γ).symm⟩
  have j : Joined s t :=
    ⟨{ toFun r := ⟨(δ r, β r), (hβ r).symm⟩
       source' := Subtype.ext (Prod.ext δ.source β.source)
       target' := Subtype.ext (Prod.ext δ.target β.target) }⟩
  let r (z : P) := z.val.1
  let q (z : P) := z.val.2
  have hr : IsLocalHomeomorph r := isLocalHomeomorph_fiberProduct_fst cf M.isCoveringMap.isLocalHomeomorph
  have e : M.coordinates ∘ q = a ∘ r := funext fun z => congrArg Subtype.val z.property.symm
  have hq : AnalyticAlongPlots (p ∘ r) (M.coordinates ∘ q) := by
    rw [e]
    intro i _ z φ hφ
    exact ha (φ := r ∘ φ)
      ⟨hφ.eventually_continuousAt.mono (fun _ hc => hr.continuous.continuousAt.comp hc), hφ.analyticAt⟩
  refine ((M.returnPlot γ).pull q continuous_subtype_val.snd hq rfl rfl).pair
    (k.pull r hr.continuous (fun m => m.analyticAt) rfl rfl) (hp.comp_isLocalHomeomorph hr) j ?_
  rw [e]; exact fun _ => coordinates _

end Plot


end OAI.NumberTheory.Transcendence.IteratedPeriods
