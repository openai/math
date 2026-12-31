module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Glow
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Taking the label limit on any spot with nonzero light
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

open LinearAlgebra.Langlands.MatrixTape _root_.Filter Set
open scoped Topology RealInnerProductSpace

namespace Sound

open Probability.Langlands

variable (h : X.Sound P w m)
include h

lemma continuous_glow : Continuous (X.glow m) := by
  have b := stdOrthonormalBasis ℝ (Herm (Shape d.size))
  rw [show X.glow m = fun l => ∑ i, ⟪b i, X.glow m l⟫ • b i from
    funext fun _ => (b.sum_repr' _).symm]
  exact continuous_finsetSum _ fun i _ => (h.tuned_glow _).continuous.smul continuous_const

lemma lit_mem (hm : m.Basic) {z : TimeGroup X.C.base.G} (hz : X.lit m z ≠ 0) :
    z.1.toAdd ∈ Icc 0 m.D ∧ X.C.paint z.2 = 1 := by
  refine ⟨Ioc_subset_Icc_self (hm.support ?_), not_ne_iff.mp (mt h.lit_off hz)⟩
  intro e
  exact hz (by rw [lit, e, zero_smul])

variable {I : Type} {U : UFrame I}

private theorem leg_limit (hm : m.Basic) {y : I → TimeGroup X.C.base.G}
    (hy : ∀ᶠ i in U.f, X.lit m (y i) ≠ 0) :
    ∃ z : TimeGroup X.C.base.G, Tendsto y U.f (𝓝 z) ∧ X.C.paint z.2 = 1 := by
  let J := {z : TimeGroup X.C.base.G | z.1.toAdd ∈ Icc 0 m.D ∧ X.C.paint z.2 = 1}
  have hj : IsCompact J := by
    have hx : IsCompact {t : Multiplicative ℝ | t.toAdd ∈ Icc 0 m.D} :=
      (isCompact_Icc (a := (0:ℝ)) (b := m.D))
    have hl : IsClosed {l | X.C.paint l = 1} := isClosed_eq X.C.paint.continuous continuous_const
    exact hx.prod hl.isCompact
  obtain ⟨z, hz, ht⟩ := hj.ultrafilter_le_nhds (U.ultra.map y)
    (le_principal_iff.mpr (hy.mono fun _ hi => h.lit_mem hm hi))
  exact ⟨z, ht, hz.2⟩

omit h in
private theorem freeze_pulse (hm : m.Basic) (y : I → Multiplicative ℝ) :
    ∃ s : Multiplicative ℝ, ∀ᶠ i in U.f, m.a (y i).toAdd = m.a s.toAdd := by
  have := hm.step.finite_range.to_subtype
  have hy : ∀ᶠ i in U.f, ∃ a : range m.a, m.a (y i).toAdd = a :=
    Eventually.of_forall fun _ => ⟨⟨_, mem_range_self _⟩, rfl⟩
  obtain ⟨⟨_, s, rfl⟩, hs⟩ := Ultrafilter.eventually_exists_iff.mp hy
  exact ⟨.ofAdd s, hs⟩

lemma flash (hm : m.Basic) {k : I → ℕ} {y : ∀ i, TimeGroup (X.C.G (k i))}
    (hy : ∀ᶠ i in U.f, X.lit m (X.C.blur (k i) (y i)) ≠ 0) :
    let l := fun i => X.C.blur (k i) (y i)
    ∃ (z : TimeGroup X.C.base.G) (s : Multiplicative ℝ) (g : I → S),
      X.C.paint z.2 = 1 ∧ Tendsto l U.f (𝓝 z) ∧
      Tendsto (fun i => X.lit m (l i)) U.f (𝓝 (X.lit m (s,z.2))) ∧
      (∀ᶠ i in U.f, X.temperature m (l i) = X.temperature m (s,z.2)) ∧
      (∀ᶠ i in U.f, (X.C.F (k i)).proj (g i) = X.C.record (k i) (y i) ∧
        (X.C.F 0).proj (g i) = (X.C.F 0).proj (X.color z.2)) := by
  intro l
  obtain ⟨z, hl, hz⟩ := h.leg_limit hm hy
  have ht : Tendsto (fun i => (l i).2) U.f (𝓝 z.2) :=
    (continuous_snd.tendsto z).comp hl
  have hc : ∀ᶠ i in U.f, X.color (l i).2 = X.color z.2 :=
    ht.eventually (h.lc_color.eventually_eq z.2)
  obtain ⟨g, hg⟩ := Eventually.choice
    (hy.mono fun i hi => h.record_color _ (h.lit_mem hm hi).2)
  obtain ⟨s, hs⟩ := freeze_pulse (U := U) hm (fun i => (l i).1)
  refine ⟨z, s, g, hz, hl, ?_, ?_, ?_⟩
  · apply Tendsto.smul
    · exact tendsto_const_nhds.congr' (EventuallyEq.symm hs)
    · exact (h.continuous_glow.tendsto _).comp ht
  · filter_upwards [hc, hs] with i e f
    rw [temperature, f, e]
    rfl
  · filter_upwards [hg, hc] with i hi e
    rwa [← e]

end Sound

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
