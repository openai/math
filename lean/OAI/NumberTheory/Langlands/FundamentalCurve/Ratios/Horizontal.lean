module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ratios.Geometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Structure
import OAI.NumberTheory.Langlands.FundamentalCurve.Ratios.Result

/-!
# Ratio geometry for separated horizontal categories and their wire restrictions

Thus Paper 2 fc:orb:ratios, by the point structure theorems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ratios

open ArithmeticIntersections Arith Point Set
open scoped Ac

open WireSys SubRightAct Filter Topology

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    {H : R.wires.SubRightAct G}

private theorem hits (h : H.Separated) (x : H.Spec) (hx : ¬ x.IsGeneric) :
    ∀ᶠ y in 𝓝 x, ∃ z, H.actPoint z x = y := by
  have ho : IsOpenMap (fun z => H.actPoint z x) :=
    Pt.embedding.isOpenMap.comp (h.orbit ⟨x,hx⟩)
  exact ho.isOpen_range.mem_nhds ⟨1, H.actPoint_one _⟩

/-- All starting wires. -/
theorem horizontal [HavePointCore] (h : H.Separated)
    (hne : HasNongeneric (H.sub.horiz false).R) :
    Geometry (H.sub.horiz false).R := by
  apply Scene.geometry
  refine ⟨hne, fun x y hx => h.maximal ⟨x,hx⟩ y, fun x hx => h.ratio ⟨x,hx⟩, ?_⟩
  intro x hx
  filter_upwards [hits h x hx] with y hy
  obtain ⟨z,hz⟩ := hy
  exact ⟨_, _, H.actPoint_injective z, hz,
    fun _ => (H.actPoint_isGeneric_iff _ _).not.mpr, h.acts z⟩

/-- Wire restriction as in `fc:orb:points`. -/
theorem wires [HavePointCore] (h : H.Separated) {W : WireClass R} (hw : W.Same H)
    (hne : HasNongeneric (W.stage H.sub false).H) :
    Geometry (W.stage H.sub false).H := by
  apply Scene.geometry
  refine ⟨hne, hw.maximal, hw.ratio, ?_⟩
  obtain ⟨c⟩ := hw.compare
  have ng (x : W.spec H.sub) (hx : ¬ x.IsGeneric) : ¬ (c.e.symm x).IsGeneric := by
    rwa [← c.generic, c.e.apply_symm_apply]
  intro x hx
  filter_upwards [c.e.symm.continuous.continuousAt.eventually (hits h _ (ng x hx))] with y hy
  obtain ⟨z,hz⟩ := hy
  refine ⟨fun a => c.e (H.actPoint z (c.e.symm a)), (W.translate H false z).c,
    c.e.injective.comp ((H.actPoint_injective z).comp c.e.symm.injective), ?_, ?_, ?_⟩
  · exact (congrArg c.e hz).trans (c.e.apply_symm_apply _)
  · intro a ha
    rw [c.generic, H.actPoint_isGeneric_iff]
    exact ng a ha
  · intro a X
    rw [c.action, c.e.apply_symm_apply]

end OAI.NumberTheory.Langlands.FundamentalCurve.Ratios
