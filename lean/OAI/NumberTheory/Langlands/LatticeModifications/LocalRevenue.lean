module

public import OAI.NumberTheory.Langlands.RevenueAcross

/-!
# Effective revenue from local masks

For activation commerce in paper 5. Local Chamber poses at different
apertures need not be compatible for deformations, activation phases etc.
More cheaply: talk to each other only through one common mask-indexed family
of raw kernels K in a target (era-level value reader credit).
If each (positive-area) mask Ω transaction yields *some assembly*
paying the required revenue from K on masks below Ω, this suffices.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C : Ac} [Abel C] [Measured C]
  {M : Type*} [GeneralizedBooleanAlgebra M] {V : C} {K : M → Sb V} {μ : M → ℝ}

def LocalRevenue (Ω : M) (K : M → Sb V) (μ : M → ℝ)
    {X : C} (b : M → Mor V X) : Prop :=
  ∃ L ν, Assembly Ω L ν b ∧ (∀ a ≤ Ω, K a = L a) ∧ ∀ a ≤ Ω, μ a = ν a

structure Locals (K : M → Sb V) (μ : M → ℝ) : Prop where
  of_ne {Ω : M} (h : μ Ω ≠ 0) : ∃ (X : C) (b : M → Mor V X), LocalRevenue Ω K μ b
  around (a : M) : ∃ Ω ≥ a, ∃ (X : C) (b : M → Mor V X), LocalRevenue Ω K μ b

lemma LocalRevenue.assembly {Ω : M} {X : C} {b : M → Mor V X}
    (h : LocalRevenue Ω K μ b) (hb : MaskBound K μ) : Assembly Ω K μ b := by
  obtain ⟨L, ν, d, q, f⟩ := h
  refine ⟨⟨d.add,d.supp,fun a => ?_⟩, hb, d.attains.trans (f Ω le_rfl).symm, d.generates⟩
  · rw [← d.supp a]
    exact (hb.anti inf_le_right).trans ((q _ inf_le_left).le.trans (d.kill _))

lemma Locals.maskBound (h : Locals K μ) : MaskBound K μ where
  anti := by
    intro a b hab
    obtain ⟨Ω,e,_,_,_,_,d,q,_⟩ := h.around b
    rw [q b e,q a (hab.trans e)]
    exact d.anti hab
  mass := by
    constructor
    · obtain ⟨Ω,e,_,_,_,_,d,_,f⟩ := h.around ⊥
      exact (f ⊥ e).trans d.mass.bot
    · intro a b hab
      obtain ⟨Ω,e,_,_,_,_,d,_,f⟩ := h.around (a ⊔ b)
      rw [f _ e, f a (le_sup_left.trans e), f b (le_sup_right.trans e), d.mass.add hab]
  bound a := by
    obtain ⟨Ω,e,_,_,_,_,d,q,f⟩ := h.around a
    rw [q a e, f a e]
    exact d.bound _

lemma Locals.revenue [LengthComplete C] (h : Locals K μ) :
    Revenue (effective K) μ := by
  apply revenue_of_assemblies
  intro Ω
  by_cases e : μ Ω = 0
  · refine ⟨0, fun _ => 0, ⟨⟨⟨rfl, by simp⟩, fun _ => rfl, by simp⟩,
      h.maskBound, by simp [e], ?_⟩⟩
    intro S _
    apply (len_faithful C).sb_eq le_top
    refine le_antisymm ((len C).sb_mono le_top) ?_
    simpa using (len C).sb_nonneg S
  obtain ⟨_,_,l⟩ := h.of_ne e
  exact ⟨_,_,l.assembly h.maskBound⟩

/-- Effective sends follow from positive-chamber tests.
Uses masks around the requested mask so the system need not have a top. -/
lemma Locals.sends [LengthComplete C] (h : Locals K μ)
    {V' : C} {K' : M → Sb V'} {μ' : M → ℝ} (h' : Locals K' μ') (f : Mor V V')
    (move : ∀ a, ∃ Ω ≥ a, ∃ (X X' : C) (b : M → Mor V X) (b' : M → Mor V' X'),
      LocalRevenue Ω K μ b ∧ LocalRevenue Ω K' μ' b' ∧
      ∃ g, ∀ i, b i ≫ₐ g = f ≫ₐ b' i) (a) :
    f.push (effective K a) ≤ effective K' a := by
  obtain ⟨Ω,e,_,_,b,b',l,l',g,c⟩ := move a
  rw [← inf_eq_right.mpr e, (l.assembly h.maskBound).effective_ker,
    (l'.assembly h'.maskBound).effective_ker,
    Mor.push_le_iff, ← Mor.ker_seq, ← c a]
  exact Mor.ker_le_seq ..

end OAI.NumberTheory.Langlands.LatticeModifications
