module

public import OAI.NumberTheory.Langlands.ED.Mix.ExactSplit

/-!
# Recovering diagonal continuity by two kernel tests
-/

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ED ArithmeticIntersections Mix Filter
open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

private theorem detect {X : Type} [TopologicalSpace X]
    (v d : X → ℝ) (u : ℝ) (hu : 0 < u) (hc : Continuous d)
    (hs : ∀ neg, UpperSemicontinuous (fun z => (↑(d z + weight neg * u * v z) : EReal))) :
    Continuous v := by
  have g : Continuous (fun z => 4 * u * v z) := by
    rw [continuous_iff_continuousAt]
    intro z
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have h (neg : Bool) : ∀ᶠ w in nhds z,
        d w + weight neg * u * v w < d z + weight neg * u * v z + ε / 2 :=
      (hs neg z _ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ (half_pos he))))
        |>.mono fun _ hw => EReal.coe_lt_coe_iff.mp hw
    filter_upwards [h true,h false,
      (hc.tendsto z).eventually (lt_mem_nhds (sub_lt_self _ (half_pos he)))]
      with w p n i
    rw [Real.dist_eq, abs_lt]
    simp only [weight] at p n
    constructor <;> linarith
  exact (g.div_const _).congr (fun _ => mul_div_cancel_left₀ _ (by positivity))

variable [Division] [Division.Laws] [PencilExtension.{0}]
  [Mix.KernelAPI] [ExactKernelAPI]
variable {R : Arith} [R.NeutralTensor] {s : Scalar R} {c : Bool}
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}

local notation "s₀" => D.sub.scalar s c

public theorem HeightSetup.diagonal (h : D.HeightSetup s c)
    (sim : ∀ z, (s₀).Similarity s₀ (D.translate c z).bundleT (TimeGroup.scale z))
    {A : Diagram Unit (D.sub.horiz c).R.B} (ha : (s₀).Horizontal A) :
    Continuous (fun z => ((s₀).pair (A.post (D.translate c z).bundleAF) A 1 1).re) := by
  have := h.group
  have := h.coherent
  let B := A.post (D.sub.horiz c).realize.bundleAF
  have hb : s.Horizontal B := (D.sub.realize_similarity h.scalar c).horiz ha
  let v z := ⟪s.vec B 1, moved s c D A z⟫_ℝ
  suffices Continuous v by
    apply this.congr
    intro z
    have e : s.vec B 1 = _ := (D.sub.coe_hvec s c ha 1).symm
    simp only [v, e]
    exact congrArg Complex.re (D.sub.inner_hvec h.scalar ((sim z).horiz ha) ha 1 1)
  apply detect v (fun z => TimeGroup.scale z * (solo A * brank (B 0)) +
    brank (A 0) * solo B) _ (mul_pos ha.pos hb.pos)
    ((TimeGroup.continuous_scale.mul continuous_const).add continuous_const)
  intro neg
  obtain ⟨t⟩ := exists_test neg
  exact (funext fun z => (split_via h.scalar ha hb z (sim z) t).2) ▸
    Mix.KernelAPI.usc h.continuous h.scales h.form t A.graph B.graph

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
