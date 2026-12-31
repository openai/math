module

public import OAI.NumberTheory.Langlands.Mask.Tiny

/-! Restricting a lit scan when mass supports one region. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter Mask

lemma lit_region {A : Type*} [GeneralizedBooleanAlgebra A]
    {μ : A → ℝ} {Ω : A} (h : ∀ a, Disjoint a Ω → μ a = 0) (c : A) :
    lit μ (bits c) ≤ lit μ (bits Ω) := by
  classical
  intro _ hs
  obtain ⟨p,hp⟩ := eventually_atBot.mp ((eventually_bits Ω).mp (eventually_lit.mp hs))
  apply eventually_lit.mpr
  refine (eventually_bits c).mpr ?_
  filter_upwards [(eventually_all_finset p.parts).mpr fun a _ => eventually_decides c a] with
    q d x hx pos
  obtain ⟨a,ha,xa⟩ : ∃ a ∈ p.parts, x ≤ a := by
    by_contra! hn
    apply pos.ne'
    apply h
    rw [← p.sup_parts]
    exact Finset.disjoint_sup_right.mpr fun a ha => (d a ha x hx).resolve_left (hn a ha)
  have ne : x ≠ ⊥ := q.ne_bot hx
  let t := Finpartition.indiscrete ne
  let v := t.extendOfLE (xa.trans (p.le ha))
  apply hp (p ⊓ v) inf_le_left x _ pos
  apply Finset.mem_erase.mpr
  exact ⟨ne,Finset.mem_image.mpr ⟨(a,x), Finset.mem_product.mpr ⟨ha,
    t.parts_subset_extendOfLE _ (Finset.mem_singleton_self _)⟩, inf_eq_right.mpr xa⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
