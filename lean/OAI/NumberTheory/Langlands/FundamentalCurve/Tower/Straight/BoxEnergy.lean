module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMesh.Mesh
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic

/-! Box energy corollary. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open MeasureTheory.Langlands

open ArithmeticIntersections Analysis.Langlands.Energy Set

variable [HaveMesh] {A : Base} [A.Valid] {T : Tower A} [T.Valid]
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion A.P G}

theorem Straight.boxLaw (h : T.Straight m) (hm : m.IsLevel) :
    BoxLaw (fun f : Profile G ↦ modeEnergy m.retainedᶜ m.law f.signal) (.id G) := by
  obtain ⟨q,hq⟩ := h
  have h : Function.Surjective q := by
    intro y
    obtain ⟨z,hz⟩ := hq.surjective hm (1,y)
    exact ⟨z.2, congrArg Prod.snd hz⟩
  obtain ⟨_,_,_,_,H⟩ := HaveMesh.costs q h 0
  exact (H (.id G) hm hq rfl).box

/-- P2 `fc:flow:boxenergy`. -/
theorem Straight.box_energy (h : T.Straight m) (hm : m.IsLevel) (B γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Set G} {x ℓ a : ℝ} {I : Set ℝ}, ThinBoundary s B γ →
      MeasurableSet I → Ioo x (x+ℓ) ⊆ I → I ⊆ Icc x (x+ℓ) →
      0 < ℓ → ℓ ≤ 1 → 0 ≤ a →
      modeEnergy m.retainedᶜ m.law (fun z ↦ Real.exp (z.1.toAdd / 2) *
        {w : TimeGroup G | w.1.toAdd ∈ I ∧ w.2 ∈ s}.indicator (fun _ ↦ a) z) ≤
        ENNReal.ofReal (C * a ^ 2 * Real.exp x * ℓ * Real.log (2 / ℓ)) := by
  obtain ⟨C,hC,hb⟩ := (h.boxLaw hm).box B γ
  refine ⟨C,hC,?_⟩
  intro s x ℓ a I hs hI hi ho hℓ hℓ' ha
  let S := {w : TimeGroup G | w.1.toAdd ∈ I ∧ w.2 ∈ s}
  have hS : MeasurableSet S :=
    (measurable_fst hI).inter (measurable_snd hs.measurableSet)
  let f₀ := S.indicator (fun _ ↦ a)
  have hf (z) : 0 ≤ f₀ z ∧ f₀ z ≤ a := by by_cases h : z ∈ S <;> simp [f₀,h,ha]
  have hss : Function.support f₀ ⊆ S := support_indicator_subset
  have hc : HasCompactSupport f₀ := by
    have hi : IsCompact {t : Multiplicative ℝ | t.toAdd ∈ Icc x (x+ℓ)} :=
      isCompact_Icc (α := ℝ)
    exact .of_support_subset_isCompact
      (isProperMap_fst_of_compactSpace.isCompact_preimage hi)
      (fun _ hz ↦ ho (hss hz).1)
  let f : Profile G := ⟨f₀, ⟨measurable_const.indicator hS, hc, a,
    fun z ↦ (Real.norm_of_nonneg (hf z).1).le.trans (hf z).2⟩, fun z ↦ (hf z).1⟩
  have hh : IsBox (.id G) x ℓ a s f :=
    ⟨fun z ↦ (hf z).2, fun z hz hs ↦ indicator_of_mem (show z ∈ S from ⟨hi hz,hs⟩) (fun _ ↦ a),
      fun _ hz ↦ ⟨ho (hss hz).1, (hss hz).2⟩⟩
  have he := ((h.boxLaw hm).regular hs.hasThinBoundary hh hℓ').2
  have hb' := ENNReal.ofReal_le_ofReal (hb hs hh hℓ hℓ')
  rw [ENNReal.ofReal_toReal he] at hb'
  have heq : f.signal.toFun = (fun z ↦ Real.exp (z.1.toAdd / 2) * f₀ z) :=
    funext f.signal_apply
  rw [heq] at hb'
  exact hb'

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
