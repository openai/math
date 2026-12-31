module

public import OAI.NumberTheory.Langlands.Plaques.Stone

/-!
# Swatches

Joint colors for finitely many coins. Only retain colors which are
seen somewhere and belong to at least one coin. This will force
coverage by the unary invoices and allow us to check discrepancy at
a representative. We can even choose an actual joint label (not
just a point of the compactification).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

structure Swatch (X : Type) where
  coins : Finset (Set X)

namespace Swatch
open Classical Set

variable {X : Type} (K : Swatch X)

abbrev Color := K.coins → Bool

def dye (x : X) : K.Color := fun i => decide (x ∈ i.val)

def t : Finset K.Color :=
  ({c | c ∈ range K.dye ∧ ∃ i, c i = true} : Set _).toFinset

def canvas (s : Set K.Color) : Set X := K.dye ⁻¹' s

def mark (U : Set X) : Set K.Color :=
  {c | c ∈ K.t ∧ ∃ h : U ∈ K.coins, c ⟨U,h⟩ = true}

lemma mark_sub (U : Set X) : K.mark U ⊆ K.t := fun _ h => h.1

lemma mem_t (c) : c ∈ K.t ↔ c ∈ range K.dye ∧ ∃ i, c i = true := Set.mem_toFinset

lemma cover {c} (hc : c ∈ K.t) : ∃ U ∈ K.coins, c ∈ K.mark U := by
  obtain ⟨⟨U,hU⟩,hu⟩ := ((K.mem_t c).mp hc).2
  exact ⟨U,hU,hc,hU,hu⟩

lemma dye_mark {U} (hU : U ∈ K.coins) (x) : K.dye x ∈ K.mark U ↔ x ∈ U := by
  constructor
  · rintro ⟨-,hU,h⟩
    exact of_decide_eq_true h
  · intro h
    exact ⟨(K.mem_t _).mpr ⟨⟨x,rfl⟩,⟨U,hU⟩,decide_eq_true h⟩,hU,decide_eq_true h⟩

lemma canvas_mark {U} (hU : U ∈ K.coins) : K.canvas (K.mark U) = U :=
  Set.ext (K.dye_mark hU)

lemma canvas_disjoint {s t} (h : Disjoint s t) :
    Disjoint (K.canvas s) (K.canvas t) := h.preimage _

lemma canvas_fixed {G : Type} [Group G] [MulAction Gᵐᵒᵖ X] {J : Subgroup G}
    (fix : ∀ U ∈ K.coins, Plaques.Fixed J U) (s) :
    Plaques.Fixed J (K.canvas s) := by
  intro j hj
  ext x
  change K.dye (MulOpposite.op j • x) ∈ s ↔ K.dye x ∈ s
  rw [show K.dye (MulOpposite.op j • x) = K.dye x from funext fun i =>
    decide_eq_decide.mpr (Set.ext_iff.mp (fix _ i.2 j hj) x)]

variable [TopologicalSpace X] (cl : ∀ U ∈ K.coins, IsClopen U)
include cl

lemma canvas_clopen (s) : IsClopen (K.canvas s) := by
  refine (isClopen_discrete s).preimage (continuous_pi fun i => ?_)
  have e : (fun x => K.dye x i) = (fun x => if x ∈ i.val then true else false) := by
    funext x
    by_cases h : x ∈ i.val <;> simp [h,dye]
  rw [e]
  exact .if (by rw [ofPred_mem_eq, (cl _ i.2).frontier_eq]; simp) continuous_const continuous_const

lemma instance_of_color {c} (hc : c ∈ K.t)
    {D : Type} {f : D → X} (hf : DenseRange f) :
    ∃ x, K.dye (f x) = c := by
  obtain ⟨x,h⟩ := ((K.mem_t c).mp hc).1
  exact hf.exists_mem_open (K.canvas_clopen cl {c}).isOpen ⟨x,h⟩

end Swatch
end OAI.NumberTheory.Langlands.LatticeModifications
