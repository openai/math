module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Estimate

/-!
# Recognizable cell cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open MeasureTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N}
variable {v : Sight B.P D}
variable [GermAPI] [TangentAPI] [SlopeTensor B.R] [B.R.Coherent]
variable {W : B.R.N}
variable {L : ℝ} {t : Tape B.P L} (s : Scene t C v)
open _root_.MeasureTheory
variable [T2Space G]

omit [GermAPI] [TangentAPI] in
lemma sandwiched {E : Set G} (h : MeasurableSet E) {e : ℝ} (he : 0 < e) :
    ∃ F U : Set G, F ⊆ E ∧ E ⊆ U ∧ IsCompact F ∧ IsOpen U ∧
      (haarProb G).real (U \ F) ≤ e := by
  have finite : haarProb G E ≠ ⊤ := measure_ne_top _ _
  have pos : ENNReal.ofReal (e/2) ≠ 0 := by positivity
  obtain ⟨F, sub, hF, h₁⟩ := h.exists_isCompact_sdiff_lt finite pos
  obtain ⟨U, sub', hU, _, h₂⟩ := h.exists_isOpen_sdiff_lt finite pos
  refine ⟨F, U, sub, sub', hF, hU, ?_⟩
  rw [show U \ F = U \ E ∪ E \ F by grind]
  refine (measureReal_union_le ..).trans ?_
  nth_rw 1 [← add_halves e]
  exact add_le_add
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂.le).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁.le).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))

lemma frame (press : Press C W)
    (hc : (B.R.ofN C).rank = 1) (hd : IsCover B D) (sync : Sync D v.γ v.θ)
    (st : Stage B D C) : s.Frame W where
  rank := press.one
  frame Z Z' {E} h ε hε := by
    let σ : Profile Unit := Z.1.profile ⊔ Z'.1.profile
    have key (Y : Gate L) :
        ∀ᶠ e in 𝓝[>] (0 : ℝ), t.mult * (e * Y.1.mass + Y.1.mass * e) < ε := by
      apply mem_nhdsWithin_of_mem_nhds
      exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa)
    obtain ⟨e, heZ, heZ', he⟩ := ((key Z).and ((key Z').and self_mem_nhdsWithin)).exists
    change 0 < e at he
    obtain ⟨F, U, sub, sub', hF, hU, small⟩ := sandwiched h he
    obtain ⟨a, ha⟩ := switch v press hc hd sync st σ hF hU (sub.trans sub') he
    have bound (Y : Gate L) (le : Y.1.profile ≤ σ) :
        s.δ Y (screen D W Y h) (ext a) ≤ t.mult * (e * Y.1.mass + Y.1.mass * e) := by
      refine (s.switch_δ Y press.one le h (hU.measurableSet.diff hF.measurableSet)
        sub sub' he.le ha).trans ?_
      have := s.mult
      have := Y.1.mass_pos
      gcongr
    exact ⟨a, (bound Z le_sup_left).trans_lt heZ, (bound Z' le_sup_right).trans_lt heZ'⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
