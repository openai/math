module

public import OAI.NumberTheory.Langlands.SmRep.Pull
public import OAI.NumberTheory.Langlands.SmRep.DualBasic
public import OAI.NumberTheory.Langlands.SmRep.FG
public import OAI.NumberTheory.Langlands.SmRep.ExactOp

/-!
# Pullback, finite generation and duals
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {f : H →ₜ* G} {π : SmRep G}

lemma exactOp_pull (f : H →ₜ* G) : ExactOp (fun π : SmRep G => π.pull f) where
  zero h := h
  ses h := .inl (h.pull f).extension

lemma fixed_pull (π : SmRep G) (f : H →ₜ* G) (S : Set H) :
    (π.pull f).fixed S = π.fixed (f '' S) := by
  ext x
  exact ⟨by rintro h _ ⟨g,hg,rfl⟩; exact h g hg,fun h g hg => h _ ⟨g,hg,rfl⟩⟩

lemma Admissible.pull (h : π.Admissible) (hf : IsOpenMap f) : (π.pull f).Admissible := by
  intro K hK
  rw [fixed_pull]
  exact h (K.map f.toMonoidHom) (hf _ hK)

lemma Admissible.of_pull (h : (π.pull f).Admissible) : π.Admissible := by
  intro K hK
  have hfin := h (K.comap f.toMonoidHom) (hK.preimage (map_continuous f))
  rw [fixed_pull] at hfin
  have le : π.fixed K ≤ π.fixed (f '' (K.comap f.toMonoidHom : Set H)) :=
    π.fixed_anti (Set.image_preimage_subset _ _)
  exact Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective _)

section

variable [IsTopologicalGroup G]

/-- Restriction across a subgroup with compact quotient preserves finite generation. -/
lemma FG.pull (h : π.FG) {S : Set G} (hS : IsCompact S)
    (hs : ∀ g : G, ∃ b : H, ∃ s ∈ S, f b * s = g) : (π.pull f).FG := by
  obtain ⟨t,ht,e⟩ := h
  let u := ⋃ x ∈ t, (fun g => π.ρ g x) '' S
  refine ⟨u, ht.biUnion (fun x _ => π.finite_image_ρ x hS), ?_⟩
  apply (Sub.eq_top_iff _).mpr
  intro x
  let T := (π.pull f).span u
  refine span_induction (π := π) (s := t) (P := fun x => x ∈ T)
    T.zero_mem (fun _ _ => T.add_mem) (fun z _ => T.smul_mem z) ?_ (by rw [e]; trivial)
  intro y hy g
  obtain ⟨b,s,hss,rfl⟩ := hs g
  rw [ρ_mul]
  exact T.stable b ((π.pull f).subset_span
    (Set.mem_iUnion₂.mpr ⟨y,hy,s,hss,rfl⟩))

variable [IsTopologicalGroup H]

def dualPull (π : SmRep G) (f : H →ₜ* G) :
    (π.dual.pull f).Hom (π.pull f).dual :=
  Hom.ofPairing _ _ π.eval (fun h => π.eval_invariant (f h))

@[simp] lemma eval_dualPull (π : SmRep G) (f : H →ₜ* G) (l : π.dual) (x : π) :
    (π.pull f).eval (π.dualPull f l) x = π.eval l x := rfl

lemma dualPull_injective (π : SmRep G) (f : H →ₜ* G) :
    Function.Injective (π.dualPull f) :=
  fun _ _ he => π.dual_ext fun _ => by rw [← π.eval_dualPull f, he, eval_dualPull]

lemma dualPull_surjective (π : SmRep G) (hf : IsOpenMap f) :
    Function.Surjective (π.dualPull f) := by
  intro l
  refine ⟨π.mkDual ((π.pull f).eval l) ?_, (π.pull f).dual_ext fun _ => rfl⟩
  have hl := hf.image_mem_nhds ((π.pull f).eval_smooth l)
  rw [map_one] at hl
  filter_upwards [hl]
  rintro _ ⟨g,hg,rfl⟩
  exact hg

def dualPullIso (π : SmRep G) (hf : IsOpenMap f) :
    (π.dual.pull f).Iso (π.pull f).dual :=
  (π.dualPull f).ofBijective ⟨π.dualPull_injective f,π.dualPull_surjective hf⟩

end

end OAI.NumberTheory.Langlands.SmRep
