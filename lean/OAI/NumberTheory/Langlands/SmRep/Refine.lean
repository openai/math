module

public import OAI.NumberTheory.Langlands.SmRep.Exact

/-!
# Refinement of two short exact sequences
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

/-- Extension of σ by π with middle term V. -/
def IsExtension (V π σ : SmRep G) : Prop :=
  ∃ (i : π.Hom V) (p : V.Hom σ), SES i p

lemma SES.extension {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p) :
    σ.IsExtension π τ := ⟨i,p,h⟩

lemma IsExtension.congr {π' σ' τ' : SmRep G} (h : σ.IsExtension π τ)
    (e : π.IsIso π') (d : σ.IsIso σ') (c : τ.IsIso τ') :
    σ'.IsExtension π' τ' := by
  obtain ⟨_,_,h⟩ := h
  exact (((h.iso_left e.some).iso_middle d.some).iso_right c.some).extension

variable {π' τ' : SmRep G}

/-- Refinement: two filtrations of length two on the same object can be
simultaneously refined with isomorphic factors (up to ordering). -/
lemma IsExtension.refine (h : σ.IsExtension π τ) (h' : σ.IsExtension π' τ') :
    ∃ A B C D : SmRep G,
      π.IsExtension A B ∧ τ.IsExtension C D ∧
      π'.IsExtension A C ∧ τ'.IsExtension B D := by
  obtain ⟨i,p,h⟩ := h
  obtain ⟨j,q,h'⟩ := h'
  let f := q.comp i
  let g := p.comp j
  refine ⟨π.sub f.ker, τ'.sub f.range, τ.sub g.range, τ.quot g.range,
    f.ses_ker_range.extension, g.range.ses.extension, ?_, ?_⟩
  · -- Compare kernels.
    let a := h'.lift (i.comp f.ker.incl) (fun x => f.ker.incl_mem x)
    have ha x : j (a x) = i (f.ker.incl x) := h'.lift_apply ..
    refine ⟨a, g.rangeRestrict, ?_, ?_, g.rangeRestrict_surjective⟩
    · intro x y he
      apply f.ker.ses.injective
      apply h.injective
      rw [← ha, ← ha, he]
    · intro y
      rw [← g.range.ses.injective.eq_iff, Hom.incl_rangeRestrict, map_zero]
      change p (j y) = 0 ↔ _
      constructor
      · intro hy
        obtain ⟨x,hx⟩ := (h.exact _).mp hy
        have hx' : x ∈ f.ker := by
          change q (i x) = 0
          rw [hx, h'.comp_apply]
        exact ⟨⟨x,hx'⟩, h'.injective ((ha _).trans hx)⟩
      · rintro ⟨x,rfl⟩
        rw [ha, h.comp_apply]
  · -- Compare cokernels.
    let d := h'.desc (g.range.proj.comp p)
      (fun y => (g.range.proj_eq_zero _).mpr (g.mem_range_self y))
    have hd y : d (q y) = g.range.proj (p y) := h'.desc_apply ..
    refine ⟨f.range.incl, d, f.range.ses.injective, ?_, ?_⟩
    · intro z
      rw [← f.range.mem_iff]
      constructor
      · obtain ⟨y,rfl⟩ := h'.surjective z
        rw [hd, g.range.proj_eq_zero]
        rintro ⟨x,hx⟩
        change p (j x) = p y at hx
        obtain ⟨t,ht⟩ := (h.exact (y - j x)).mp (by rw [map_sub,hx,sub_self])
        exact ⟨t, show q (i t) = q y by rw [ht, map_sub, h'.comp_apply, sub_zero]⟩
      · rintro ⟨x,rfl⟩
        change d (q (i x)) = 0
        rw [hd, h.comp_apply, map_zero]
    · intro z
      obtain ⟨z,rfl⟩ := g.range.ses.surjective z
      obtain ⟨y,rfl⟩ := h.surjective z
      exact ⟨_, hd y⟩

end OAI.NumberTheory.Langlands.SmRep
