module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermWindowAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.ControlProof

/-!
# Patching probes in the time coordinate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}

variable [GermAPI] {W : R.N} (v : Sight P D)
variable (σ : Profile Unit)

lemma slice {S : Set (TimeGroup Unit)} (h : MeasurableSet S)
    (a b : SeedExpr D W) :
    ∃ e : SeedExpr D W, ∀ (z : TimeGroup G) (d : ℝ),
      d ≤ σ (z.1, ()) * scale z →
        ((z.1, ()) ∈ S → v.value d z e = v.value d z a) ∧
        ((z.1, ()) ∉ S → v.value d z e = v.value d z b) := by
  let p : SeedExpr D W := .leaf (.step (σ.restrict h))
  let q : SeedExpr D W := .leaf (.step (σ.restrict h.compl))
  refine ⟨(q ⊓ a) ⊔ (p ⊓ b), ?_⟩
  intro z d hd
  have key (H : Set (TimeGroup Unit)) (hH : MeasurableSet H) :
      v.value (C := W) d z (.leaf (.step (σ.restrict hH))) =
        v.γ.mark (R.ofN W) d (H.indicator σ.toFun (z.1, ()) * scale z) :=
    JetLaw.Probe.window_mark ..
  constructor <;> intro hz <;>
      change (v.value d z q ⊓ v.value d z a) ⊔ (v.value d z p ⊓ v.value d z b) = _
  · rw [key Sᶜ, key S, indicator_of_mem hz, indicator_of_notMem (show _ ∉ Sᶜ from fun hn => hn hz),
      zero_mul, v.γ.mark_of_ge _ hd, v.γ.mark_of_nonpos _ _ le_rfl]
    simp
  · rw [key Sᶜ, key S, indicator_of_mem (mem_compl hz), indicator_of_notMem hz,
      zero_mul, v.γ.mark_of_ge _ hd, v.γ.mark_of_nonpos _ _ le_rfl]
    simp

lemma patch_time (P' : (z : TimeGroup G) → (d : ℝ) → v.γ.Cut (R.ofN W) d → Prop)
    (η : ℝ) (hη : 0 < η)
    (h : ∀ x : Multiplicative ℝ, ∃ a : SeedExpr D W, ∀ (z : TimeGroup G),
      |z.1.toAdd - x.toAdd| < η → ∀ d, 0 < d → d ≤ σ (z.1, ()) * scale z →
        P' z d (v.value d z a)) :
    ∃ a : SeedExpr D W, ∀ (z : TimeGroup G) (d), 0 < d → d ≤ σ (z.1, ()) * scale z →
      P' z d (v.value d z a) := by
  let U (x : Multiplicative ℝ) : Set (TimeGroup Unit) :=
    {z | |z.1.toAdd - x.toAdd| < η}
  have hU (x) : IsOpen (U x) := isOpen_lt (by fun_prop) continuous_const
  have hc : IsCompact (tsupport σ.toFun) := σ.hasCompactSupport
  obtain ⟨t, sub⟩ := hc.elim_finite_subcover U hU (by
    intro z _
    exact mem_iUnion.mpr ⟨z.1, by simpa [U]⟩)
  have aux (s : Finset (Multiplicative ℝ)) :
      ∃ a : SeedExpr D W, ∀ (z : TimeGroup G) (d), 0 < d → d ≤ σ (z.1, ()) * scale z →
        (z.1, ()) ∈ ⋃ x ∈ s, U x → P' z d (v.value d z a) := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨.leaf (.step 0), by simp⟩
    | @insert x s _ ih =>
      obtain ⟨a, ha⟩ := h x
      obtain ⟨b, hb⟩ := ih
      obtain ⟨e, he⟩ := slice v σ (hU x).measurableSet a b
      refine ⟨e, ?_⟩
      intro z d hd hd' hz
      by_cases hz' : (z.1, ()) ∈ U x
      · rw [(he z d hd').1 hz']
        exact ha z hz' d hd hd'
      · rw [(he z d hd').2 hz']
        apply hb z d hd hd'
        simpa [hz'] using hz
  obtain ⟨a, ha⟩ := aux t
  exact ⟨a, fun z d hd le => ha z d hd le <| sub <| subset_tsupport _ <|
    (pos_of_mul_pos_left (hd.trans_le le) (scale_pos z).le).ne'⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
