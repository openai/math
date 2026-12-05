module

public import OAI.Yamabe.Continuation.LiftingProblem
public import OAI.Yamabe.Continuation.ForcingStages
public import OAI.Yamabe.Continuation.StratumExtension
public import OAI.Yamabe.Degree.ParameterRegularity
public import OAI.Yamabe.Degree.SliceOrientation
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Degree.FamilyContinuity
import Mathlib.Analysis.Convex.Contractible

namespace OAI

/-!
# Producing states and moves from a stack

Regular strata are oriented manifolds in the degrees needed.
Orientations use the whole configuration space before taking quotient,
to coherently normalize across stabilizations: choose the orientation of
the family normalized by a fixed orientation at the pair of origins,
then on strata use the bridge from gauge-Fredholm orientation to
atlas (`OrientedFamily.atlas`).
-/

set_option autoImplicit false
noncomputable section

namespace Yamabe.Continuation
open Degree Fredholm Filter Topology

variable {I : Type}

namespace EquationLayer.RegularEquation

variable {l : EquationLayer I}

private def Normalized (s : ParameterStage I) (f : s.parameters → l.X → l.Y)
    (o : ∀ p, OrientationField l.a (f p)) : Prop :=
  (∀ p x, FamilyDataAt l.a l.b f o l.d p x) ∧ o 0 0 = Classical.choice inferInstance

private theorem normalized_heq (s : ParameterStage I) {f f' : s.parameters → l.X → l.Y}
    {o : ∀ p, OrientationField l.a (f p)} {o' : ∀ p, OrientationField l.a (f' p)}
    (h : Normalized (l := l) s f o) (h' : Normalized (l := l) s f' o')
    (he : f = f') (p : s.parameters) (x : l.X) :
    HEq (o p x) (o' p x) := by
  subst f'
  have : o = o' := family_sound_eq h.1 h'.1 (h.2.trans h'.2.symm)
  subst o'
  rfl

variable (h : l.RegularEquation) (hg : 0 ≤ l.index) (s : ParameterStage I)
include h hg

private theorem exists_normalized : ∃ o, Normalized (l := l) s (l.eval s) o := by
  apply family_exists_sound (h.eval_global s)
  · exact fun p x => SmoothFamilyAt.of_contDiffAt (h.eval_smooth s).contDiffAt
  · rw [l.eval_zero]
    exact h.orient hg

/-- Orientation of the forcing family. -/
public def orientation (h : l.RegularEquation) (hg : 0 ≤ l.index) (s : ParameterStage I) :
    ∀ p, OrientationField l.a (l.eval s p) :=
  (h.exists_normalized hg s).choose

private theorem normalized :
    Normalized (l := l) s (l.eval s) (h.orientation hg s) :=
  (h.exists_normalized hg s).choose_spec

public theorem family_sound (p : s.parameters) (x : l.X) :
    FamilyDataAt l.a l.b (l.eval s) (h.orientation hg s) l.d p x :=
  (h.normalized hg s).1 p x

public theorem orientation_extend {J : Type} [Fintype J] (j : J → I)
    (p : s.parameters) (x : l.X) :
    HEq (h.orientation hg (s.extend j) (p, 0) x) (h.orientation hg s p x) := by
  let ι (p : s.parameters) : (s.extend j).parameters := (p, 0)
  have hi : Continuous ι := continuous_id.prodMk continuous_const
  have hn : Normalized (l := l) s
      (fun p => l.eval (s.extend j) (ι p)) (fun p => h.orientation hg (s.extend j) (ι p)) :=
    ⟨fun p x => (h.family_sound hg (s.extend j) (ι p) x).comp hi.continuousAt,
     (h.normalized hg (s.extend j)).2⟩
  exact normalized_heq s hn (h.normalized hg s) (funext (l.eval_extend_zero s j)) p x

end EquationLayer.RegularEquation

namespace LayerFamily

@[expose] public def grade (S : LayerFamily I) (k : ℕ) : ℤ := (S.layer k).index

namespace Comparison

variable {S : LayerFamily I} (h : S.Comparison) (s : ParameterStage I)
include h

public theorem regOpen (k : ℕ) :
    IsOpen {z : {z : S.SolutionSpace s // z.k = k} | z.val.reg} := by
  refine Eq.mp (congrArg IsOpen (Set.ext ?_)) (((h.regular_equations k).isOpen_reg s).preimage
    ((h.properFamily s).isEmbedding_config k).continuous)
  intro z
  exact z.val.reg_config z.property

public theorem paramReg (k : ℕ) :
    RegularFamily (S.layer k).a (S.layer k).b ((S.layer k).eval s) (S.layer k).d (S.pq s k) := by
  let l := S.layer k
  have hl : l.RegularEquation := h.regular_equations k
  refine ⟨(hl.fredholmEquation 0).aGood, (hl.fredholmEquation 0).bGood, hl.eval_equivariant s,
    (h.properFamily s).isEmbedding_pq k, ?_⟩
  rintro p x ⟨z, hz⟩
  have hp : z.val.p = p := congrArg Prod.fst hz
  subst p
  have hx : l.a.orbitProjection x = (z.val.cfg z.property.1).val := congrArg Prod.snd hz.symm
  have hxU := hl.mem_U hx
  have he := (hl.solution_iff s z.val.p hx).mp (z.val.solution_config z.property.1)
  have hd := (hl.reg_iff s z.val.p hx).mp ((z.val.reg_config z.property.1).mpr z.property.2)
  have hg := hl.eval_global s z.val.p
  refine ⟨he, hl.free x hxU, (hl.eval_smooth s).contDiffAt, hg.fredholm x, hg.index x, hd, ?_⟩
  have hn : ∀ᶠ v in 𝓝 (z.val.p, x), v.2 ∈ l.U :=
    continuous_snd.continuousAt.eventually (hl.openU.mem_nhds hxU)
  filter_upwards [hn, (hl.isOpen_surjective_eval s).mem_nhds hd] with v hvU hvd hv
  let q : l.Configuration := ⟨l.a.orbitProjection v.2, v.2, hvU, rfl⟩
  exact ⟨S.jr s k ⟨(v.1, q), ⟨v.2, hvU, rfl, hv⟩, ⟨v.2, hvU, rfl, hvd⟩⟩, rfl⟩

public theorem orientedReg (k : ℕ) (hg : 0 ≤ (S.layer k).index) :
    OrientedFamily (S.layer k).a (S.layer k).b ((S.layer k).eval s) (S.layer k).d (S.pq s k)
      ((h.regular_equations k).orientation hg s) :=
  ⟨h.paramReg s k,
   fun p x _ => ((h.regular_equations k).family_sound hg s p x).plim,
   fun p x _ => ((h.regular_equations k).family_sound hg s p x).respects⟩

omit h

/-- Position at a stage with oriented parameter space. -/
@[expose, implicit_reducible] public def state
    (h : S.Comparison) (s : ParameterStage I) (o : LinearOrientation s.parameters) : StratumInduction.StratifiedSpace S.grade where
  X := S.SolutionSpace s
  met := (h.properFamily s).metrizable
  lc := (h.properFamily s).locallyCompactSpace
  n := (Module.finrank ℝ s.parameters : ℤ) - 1
  stratumIndex := SolutionSpace.k
  upper := (h.properFamily s).upper
  regular := SolutionSpace.reg
  regular_open := h.regOpen s
  dim k := (S.layer k).d + Module.finrank ℝ s.parameters
  dim_eq k := by
    unfold grade EquationLayer.index
    omega
  local_dimension k := (h.paramReg s k).locDim rfl
  atlas k hg := (h.orientedReg s k hg).atlas o rfl

include h in
public theorem reg_enlarge {J : Type} [Fintype J] (j : J → I) (z : S.SolutionSpace s) (hr : z.reg) :
    (enlarge j z).reg :=
  (h.regular_equations z.k).reg_extend s j hr

/-- Product orientation on extended stage (written with transport). -/
@[expose] public def extended (s : ParameterStage I) (o : LinearOrientation s.parameters) {J : Type}
    [Fintype J] (j : J → I) (o' : LinearOrientation (J → ℝ)) : LinearOrientation (s.extend j).parameters :=
  LinearOrientation.map (ContinuousLinearEquiv.refl ℝ (s.parameters × (J → ℝ))).toLinearEquiv (LinearOrientation.prod o o')

/-- Extension of stage gives a stabilization. -/
@[expose, implicit_reducible] public def move
    (h : S.Comparison) (s : ParameterStage I) (o : LinearOrientation s.parameters)
    {J : Type} [Fintype J] (j : J → I) (o' : LinearOrientation (J → ℝ)) :
    StratumInduction.Stabilization (h.state s o) (h.state (s.extend j) (extended s o j o')) where
  i := enlarge j
  embedding := isEmbedding_enlarge j
  preserves_index _ := rfl
  reg := h.reg_enlarge s j
  E := J → ℝ
  o := o'
  f := fun (z : S.SolutionSpace (s.extend j)) => z.p.2
  continuous := continuous_p.snd
  image := range_enlarge j
  shift := by
    change (Module.finrank ℝ (s.parameters × (J → ℝ)) : ℤ) - 1 =
      (Module.finrank ℝ s.parameters : ℤ) - 1 + Module.finrank ℝ (J → ℝ)
    rw [Module.finrank_prod]
    omega
  product k hg := by
    let i (z : S.M s k) : S.M (s.extend j) k :=
      ⟨enlarge j z.val, z.property.1, h.reg_enlarge s j z.val z.property.2⟩
    refine (h.orientedReg s k hg).productCharts (h.orientedReg (s.extend j) k hg)
      o (extended s o j o') o' rfl rfl i (ContinuousLinearEquiv.refl ℝ (s.parameters × (J → ℝ)))
      ?_ rfl ((S.layer k).eval_extend_zero s j) ((h.regular_equations k).orientation_extend hg s j)
    exact fun z => Prod.ext rfl (congrArg Subtype.val (config_enlarge j z.val z.property.1))

end Comparison
end LayerFamily
end Yamabe.Continuation

end

end OAI
