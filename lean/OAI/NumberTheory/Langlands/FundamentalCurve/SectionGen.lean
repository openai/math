module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SectionGeneration
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Unbox
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryConst
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.RightAct.IsContinuous.LieFix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel

/-! Section generation via Lie levels. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac
open ArithmeticIntersections Tower Arith WireSys

private lemma pre {R : Arith} [R.NeutralTensor] (X : R.N) {Y Z : R.N}
    (f : Mor Y Z) (p : R.wires.pred (X ⊗ₒ Z)) :
    R.wires.pre (X ◁ₐ f) p =
      ((R.ofN X).gen ◁ₐ (R.ofN Y).map (R.ofN Z) f).pull p := by
  change (((R.ofN X).tensor (R.ofN Y)).map ((R.ofN X).tensor (R.ofN Z))
    ((R.ofN X).obj ◁ₐ f)).pull p = _
  erw [Bundle.map_tensor,Bundle.map_aid]

section

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]
variable [KernelAPI] [HaveTiltTrick] [LevelSourceAPI] [TowerAPI]
  (A : T.Atlas) [A.Valid]
  (U : B.R.wires.Sub) (closed : U.AttainClosed)
  (const : ∀ {X} (x : B.R.wires.pred X), (B.R.ofN X).Clear x → U.mem x)

include A closed const

private lemma level_gen (L : T.Level)
    (kernels : ∀ (V : Set L.K) (ms : MeasurableSet V)
      (i : Box (1/50)) (w : ℝ) (hw : 0 ≤ w), i.mass < w →
      U.mem (X := (A.tapeValid.neutral hw).inN)
        ((A.proj L).kernel w (i.bar ms))) :
    L.D.sub ≤ U := by
  intro X x hx
  have d := (closed.metricClosed X).preimage (L.D.sub.incl.isometry (X := X)).continuous
  refine d.closure_subset (closure_mono ?_ (L.dense X ⟨x,hx⟩))
  intro y hy
  have hr : (B.R.ofN X).Rational (L.D.sub.incl y) := Bundle.d_ne_bot.mp hy
  have hk := (A.proj_isTape L).source_good
  have core := (L.mem_iff_core _).mp (L.D.sub.incl_mem y)
  refine closed (x := L.D.sub.incl y) (fun ε he => ?_)
  obtain ⟨p⟩ := (inferInstance : Nonempty Nat.Primes)
  obtain ⟨w,hw,u,i,V,ms,pos,-,n,r,e⟩ :=
    (hk.unbox (by norm_num) A.tapeValid (A.proj_isTape L).label
      core hr (p := p) (A.uses.symm ▸ Set.mem_univ _) he).exists
  let Y := (A.tapeValid.neutral pos.le).inN
  let Z := (A.tapeValid.neutral hw.le).inN
  let f : Mor Y Z := A.tape.radT p u w
  have m : B.R.wires.mass Y = (A.tape.T u).rank := Sb.rk_top _
  have sections := hk.sectionLaws.clear_sections hw.le core
  refine ⟨Y,_,r.trans_eq m.symm,U.pre (X ◁ₐ f) (U.sup (const _ sections)
    (U.lcyl X (kernels V ms i w hw.le n))),?_⟩
  rw [pre,wires_cyl,wires_lcyl,m]
  exact e

end

public theorem sectionGeneration [TowerAPI] [LevelSourceAPI] [KernelAPI] [HaveTiltTrick] :
    SectionGeneration where
  generate := by
    intro B _ _ T _ _ A _ _ U closed const H _ hh kernels
    have := T.complete.attained
    have lift := T.D.sub.incl.attainClosed_image closed T.D.sub.incl.attainClosed_range
    let L := Level.full (T := T)
    have clear {X} (x : B.R.wires.pred X) (h : (B.R.ofN X).Clear x) :
        (T.D.sub.incl.image U).mem x := by
      have m := (L.mem_iff_core x).mpr (L.sample_action.core_clear X.property h)
      exact ⟨⟨x,m⟩, const ((L.const_iff _).mpr h), rfl⟩
    intro X x hx
    apply (closed.metricClosed X).closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε he
    have cont : T.D.fiber.action.IsContinuous :=
      T.complete.continuous.comp _ (continuous_const.prodMk continuous_id)
    obtain ⟨q,hq,y,hy,d⟩ := cont.approx_lie_invariant H hh hx he
    refine ⟨y,T.D.sub.incl.app_mem_image.mp ?_,d⟩
    refine level_gen A _ lift clear (.lie q) ?_ ?_
    · intro V ms i w hw n
      have inv : ∀ g ∈ H, ∀ z, z*g ∈ (q.proj ⁻¹' V) ↔ z ∈ q.proj ⁻¹' V := by
        intro g hg z
        rw [Set.mem_preimage,map_mul,(q.proj_eq_one _).mpr (hq hg),mul_one]
        rfl
      let ms' := q.proj.continuous.measurable ms
      refine ⟨_,kernels _ ms' inv i ⟨w,hw⟩ n,?_⟩
      have e := L.incl_takeCut (A.isTape.mem_kernel hw (i.bar ms'))
      exact e.trans (A.labelValid.kernel_post A.tapeValid _ q.proj_surjective w (i.bar ms)).symm
    · rw [← (Level.lie q).fix_kernel]
      exact ⟨y,hy,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
