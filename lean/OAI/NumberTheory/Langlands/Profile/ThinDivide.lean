module

public import OAI.NumberTheory.Langlands.Profile.Thin

/-!
# Disjoint splitting with thin increments
-/

public section

namespace OAI.NumberTheory.Langlands.Profile

open Function Set
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G]

theorem divide_thin {a b : Profile G} (ab : a ≤ b)
    {U} (hU : U ∈ 𝓝 (1 : TimeGroup G)) {c} (hc : ∀ z, (b-a) z ≤ c)
    (P : Profile G → Prop) (base : P a)
    (small : ∀ q, a ≤ q → q ≤ b → ∀ z ∈ tsupport (b-a : Profile G), (q-a).Thin U c z → P q)
    (join : ∀ d e, d ≤ b → e ≤ b → d ⊓ e = a → P d → P e → P (d ⊔ e)) :
    P b := by
  obtain ⟨V,hVU,hV,h1⟩ := mem_nhds_iff.mp hU
  let K := tsupport (b-a : Profile G)
  let cell (z : K) : Set (TimeGroup G) := {x | x * z.val⁻¹ ∈ V}
  have op (z) : IsOpen (cell z) := hV.preimage (by fun_prop)
  have cv : K ⊆ ⋃ z, cell z :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, show x * x⁻¹ ∈ V from by simpa⟩
  obtain ⟨f,cf⟩ := (b-a).hasCompactSupport.elim_finite_subcover cell op cv
  suffices ∀ s : Finset K, ∀ q : Profile G, a ≤ q → q ≤ b →
      (∀ x, q x ≠ a x → x ∈ ⋃ z ∈ s, cell z) → P q by
    refine this f b ab le_rfl (fun x h => cf (subset_tsupport _ ?_))
    rw [mem_support, sub_apply]
    have := ab x
    exact (lt_sup_of_lt_left (sub_pos.mpr (lt_of_le_of_ne this (Ne.symm h)))).ne'
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro q aq qb k
    have : q = a := by ext x; by_contra e; simpa using k x e
    simpa only [this]
  | @insert z s _ ih =>
    intro q aq qb k
    let d := a ⊔ q.restrict (op z).measurableSet
    let e := a ⊔ q.restrict (op z).measurableSet.compl
    have k₁ (x) (h : x ∈ cell z) : d x = q x ∧ e x = a x := by
      simp [d,e,h,aq x,a.nonneg_apply x]
    have k₂ (x) (h : x ∉ cell z) : d x = a x ∧ e x = q x := by
      simp [d,e,h,aq x,a.nonneg_apply x]
    have m : d ⊓ e = a := by
      ext x; rw [inf_apply]
      by_cases h : x ∈ cell z
      · rw [(k₁ x h).1,(k₁ x h).2]; exact min_eq_right (aq x)
      rw [(k₂ x h).1,(k₂ x h).2]; exact min_eq_left (aq x)
    have j : d ⊔ e = q := by
      ext x; rw [sup_apply]
      by_cases h : x ∈ cell z
      · rw [(k₁ x h).1,(k₁ x h).2]; exact max_eq_left (aq x)
      rw [(k₂ x h).1,(k₂ x h).2]; exact max_eq_right (aq x)
    obtain ⟨db,eb⟩ := sup_le_iff.mp (j.le.trans qb)
    rw [← j]
    apply join d e db eb m
    · apply small _ le_sup_left db z z.property
      constructor
      · intro x hx
        apply hVU
        by_contra h
        apply hx; change (d-a) x = 0
        rw [sub_apply,(k₂ x h).1,sub_self,sup_idem]
      · intro x
        apply le_trans _ (hc x)
        rw [sub_apply,sub_apply]
        exact sup_le_sup (sub_le_sub (db x) le_rfl) le_rfl
    · apply ih _ le_sup_left eb
      intro x hx
      by_cases h : x ∈ cell z
      · exact (hx (k₁ x h).2).elim
      rw [(k₂ x h).2] at hx
      simpa [h] using k x hx

end OAI.NumberTheory.Langlands.Profile
