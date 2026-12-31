module

public import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Varying domains in the local marking principle

When there needn't be any single context in which **all** generators have been
seen to be joint. E.g., combining physical and literal generators depending
on the choice of a sufficiently small domain.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Jensen
open Rack BLine Set Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac} [Tensor C] [Rows C] {S : LMS C}

variable {A : Row C}

def HasMarkAt (g : Set (BLine K) → Gens S K) (x : K → S A) (p : BLine K) : Prop :=
  ∃ W ∈ 𝓝 p, ∀ V, IsOpen V → p ∈ V → V ⊆ W → MarkOn S V (g V) x

def stalks (g : Set (BLine K) → Gens S K) (U : Set (BLine K)) : Gens S K :=
  fun _ => {x | ∀ p ∈ U, HasMarkAt g x p}

variable {g : Set (BLine K) → Gens S K} {U : Set (BLine K)}

theorem stalks_anti : Antitone (stalks g) := fun _ _ h _ _ hx p hp => hx p (h hp)

variable [IsAlgClosed K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma at_word {x : K → S A} {p : BLine K} (hp : p ∈ U)
    (hx : Expr S (HarmAt p) (stalks g U) x) : HasMarkAt g x p := by
  induction hx with
  | var hx => exact hx p hp
  | const => exact ⟨_, univ_mem, fun _ _ _ _ => .const _⟩
  | act e _ ix =>
    obtain ⟨_,hv,hx⟩ := ix
    exact ⟨_, hv, fun _ h k i => (hx _ h k i).act e⟩
  | sum a _ _ ix iy =>
    obtain ⟨_,hv,hx⟩ := ix
    obtain ⟨_,hw,hy⟩ := iy
    exact ⟨_, inter_mem hv hw, fun _ h k i =>
      (hx _ h k (i.trans inter_subset_left)).sum a
        (hy _ h k (i.trans inter_subset_right))⟩
  | mul _ _ ix iy =>
    obtain ⟨_,hv,hx⟩ := ix
    obtain ⟨_,hw,hy⟩ := iy
    exact ⟨_, inter_mem hv hw, fun _ h k i =>
      (hx _ h k (i.trans inter_subset_left)).mul
        (hy _ h k (i.trans inter_subset_right))⟩
  | shift hf _ ix =>
    obtain ⟨_,hv,hx⟩ := ix
    exact ⟨_, inter_mem hv hf.eventually, fun _ h k i =>
      (hx _ h k (i.trans inter_subset_left)).shift (fun _ e => (i e).2)⟩

theorem on_stalks (hu : IsOpen U) (h : ∀ V, IsOpen V → V ⊆ U → On S V (g V)) :
    On S U (stalks g U) where
  reg hx := .of_cover fun p hp => by
    obtain ⟨_,hv,hx⟩ := hx p hp
    obtain ⟨_,i,o,k⟩ := mem_nhds_iff.mp hv
    exact ⟨_, k, (hx _ o k i).reg⟩
  rank hx p hp := by
    obtain ⟨_,hv,hx⟩ := hx p hp
    obtain ⟨_,i,o,k⟩ := mem_nhds_iff.mp (inter_mem hv (hu.mem_nhds hp))
    exact (hx _ o k (i.trans inter_subset_left)).rank o (h _ o (i.trans inter_subset_right)) p k
  test hp _ _ hx := by
    obtain ⟨_,hv,hx⟩ := at_word hp hx
    obtain ⟨_,i,o,k⟩ := mem_nhds_iff.mp (inter_mem hv (hu.mem_nhds hp))
    exact ((h _ o (i.trans inter_subset_right)).markedOn o).test k
      (.var (hx _ o k (i.trans inter_subset_left)))

end OAI.NumberTheory.Langlands.Jensen
