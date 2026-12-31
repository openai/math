module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Stab.RationalCal
public import OAI.NumberTheory.Langlands.GField.Restrict
import OAI.NumberTheory.Langlands.LFieldCountable
import OAI.NumberTheory.Langlands.LocalWeil.Topology

/-!
# Finite-level criterion for rational calibration
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Stab

open LocalWeil

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    {X : Type} [MulAction (TimeGroup K) X]

lemma proj_eq {α β : Type} [TopologicalSpace β]
    {A : Set α} {B : Set β} {f : α → AbsGal ℚ} {g : β → AbsGal ℚ}
    (hB : IsCompact B) (hg : Continuous g)
    (h : ∀ E : GField, ∀ x ∈ A, ∃ y ∈ B, E.proj (g y) = E.proj (f x)) :
    ∀ x ∈ A, ∃ y ∈ B, g y = f x := by
  intro x hx
  let C (E : GField) := {σ ∈ g '' B | E.proj σ = E.proj (f x)}
  have hc (E) : IsCompact (C E) :=
    (hB.image hg).inter_right (isClosed_eq E.continuous_proj continuous_const)
  have hn (E) : (C E).Nonempty := by
    obtain ⟨y, hy, he⟩ := h E x hx
    exact ⟨g y, ⟨y, hy, rfl⟩, he⟩
  have hm : Antitone C := by
    intro E D h σ hs
    exact ⟨hs.1, by simpa using congrArg (GField.res h) hs.2⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hm.directed_ge hn hc fun E => (hc E).isClosed
  rw [Set.mem_iInter] at hσ
  obtain ⟨y, hy, rfl⟩ := (hσ ⊥).1
  refine ⟨y, hy, AlgEquiv.ext fun a => ?_⟩
  obtain ⟨E, b, rfl⟩ := GField.exists_emb a
  rw [← E.emb_proj, ← E.emb_proj, (hσ E).2]

variable {K} [TopologicalSpace X] [T2Space X] [ContinuousSMul (TimeGroup K) X]

public theorem calibrates_of_finite (x : X) {p : Place ℚ} (l : ClosureHom ℚ p.Comp)
    (h : ∀ (E : GField) (t : Multiplicative ℝ) (σ : E.G),
      (∃ z, z • x = x ∧ z.1 = t ∧ E.proj (TimeGroup.gal K z) = σ) ↔
      (∃ w, ntime _ w = t ∧ E.proj (l.galMap (toGalois _ w)) = σ)) :
    Calibrates K x l := by
  intro t σ
  let f := TimeGroup.gal K
  let g := l.galMap.comp (toGalois _)
  let A := {z : TimeGroup K | z • x = x ∧ z.1 = t}
  let B := ntime p.Comp ⁻¹' {t}
  constructor
  · rintro ⟨z, hz, ht, rfl⟩
    refine proj_eq (A := A) (B := B) (f := f) ?_ g.continuous ?_ z ⟨hz, ht⟩
    · exact (isProperMap_ntime _).isCompact_preimage isCompact_singleton
    · rintro E u ⟨hu, ht⟩
      exact (h E ..).mp ⟨u, hu, ht, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hc : IsCompact A :=
      (isProperMap_fst_of_compactSpace.isCompact_preimage isCompact_singleton).inter_left
        (isClosed_eq (continuous_id.smul continuous_const) continuous_const)
    have hs : ∀ E : GField, ∀ v ∈ B, ∃ z ∈ A, E.proj (f z) = E.proj (g v) := by
      intro E v hv
      obtain ⟨z, hz, ht, h⟩ := (h E ..).mpr ⟨v, hv, rfl⟩
      exact ⟨z, ⟨hz, ht⟩, h⟩
    obtain ⟨z, ⟨hz, ht⟩, h⟩ := proj_eq hc f.continuous hs w hw
    exact ⟨z, hz, ht, h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Stab
