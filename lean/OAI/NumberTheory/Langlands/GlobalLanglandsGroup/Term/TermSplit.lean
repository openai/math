module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermLevi
import OAI.NumberTheory.Langlands.Blocks.Refine
import OAI.NumberTheory.Langlands.Decompose

/-!
# Split a Levi block

A distribution invariant along a refinement obtained by splitting
one block gives a longer feasible partition (if nonzero).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Filter _root_.MeasureTheory MGL Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

structure Partial (π : HilbRep G) (s : Blocks n ι) (i : ι)
    {κ : Type} [Fintype κ] [LinearOrder κ] (b : Blocks (s.size i) κ)
    (L : π.ASmooth →ₗ[ℂ] ℂ) : Prop where
  bounded : ∃ d, Bounded π d L
  big {u} : u ∈ s.lowerUnipotent (Adele F) → ∀ v, L (π.aρ u v) = L v
  small {u} : u ∈ b.unipotent (Adele F) → ∀ v,
    L (π.aρ (insertBlock s i (contragredient u)) v) = L v
  rat (γ : ∀ j, MGL (s.size j) F) : γ i ∈ b.lower F → ∀ v,
    L (π.aρ (s.block (fun j => rat (γ j))) v) = L v

variable {i : ι}

lemma Partial.inv {κ : ι → Type} [∀ j, Fintype (κ j)] [∀ j, LinearOrder (κ j)]
    (t : ∀ j, Blocks (s.size j) (κ j))
    (hs : ∀ j, j ≠ i → Fintype.card (κ j) = 1) (h : Partial π s i (t i) L) :
    Invariant π (s.refine t) L where
  bound := h.bounded
  rat γ v := by
    rw [s.block_refine, rat_block]
    exact h.rat _ ((t i).block_mem_lower _) v
  unip u hu v := by
    rw [Blocks.mem_lowerUnipotent_iff_contragredient, Blocks.mem_unipotent_refine] at hu
    obtain ⟨hu, hp⟩ := hu
    let g : s.parabolic (Adele F) := ⟨_, hu⟩
    let z := s.unipotentPart g
    let p := s.proj g
    have he : z.val * insertBlock s i (p i) = contragredient u := by
      have hi : Pi.mulSingle i (p i) = p := by
        funext j
        by_cases eji : j = i
        · subst j; simp
        rw [Pi.mulSingle_eq_of_ne eji]
        have : Subsingleton (κ j) := Fintype.card_le_one_iff_subsingleton.mp (hs j eji).le
        refine (Units.ext (Matrix.ext fun a b => ?_)).symm
        exact ((t j).mem_unipotent.mp (hp j)) (by exact (Subsingleton.elim _ _).le)
      change z.val * s.block (Pi.mulSingle i (p i)) = _
      rw [hi]
      exact s.unipotentPart_mul_block g
    have hz : contragredient z.val ∈ s.lowerUnipotent (Adele F) := by
      rw [Blocks.mem_lowerUnipotent_iff_contragredient, contragredient_contragredient]
      exact z.property
    rw [← contragredient_contragredient u, ← he, map_mul, contra_insert,
      π.aρ_mul, h.big hz]
    exact h.small (hp i) v

/-- Aux for a family of partitions specified at one index. -/
structure Subdiv (m : ℕ) where
  idx : Type
  [fin : Fintype idx]
  [ord : LinearOrder idx]
  blocks : Blocks m idx
  pos : ∀ k, 0 < blocks.size k

attribute [instance] Subdiv.fin Subdiv.ord

lemma Partial.zero (hs : ∀ j, 0 < s.size j)
    (hm : ∀ r, Feasible π r → r ≤ Fintype.card ι)
    {κ : Type} [Fintype κ] [LinearOrder κ] {b : Blocks (s.size i) κ}
    (hb : ∀ k, 0 < b.size k) (hc : 1 < Fintype.card κ)
    (h : Partial π s i b L) : L = 0 := by
  let u j : Subdiv (s.size j) :=
    ⟨Unit, ⟨fun _ => s.size j, by simp⟩, fun _ => hs j⟩
  let w : Subdiv (s.size i) := ⟨κ, b, hb⟩
  let r := Function.update u i w
  have he : r i = w := Function.update_self ..
  have hs' j (hj : j ≠ i) : Fintype.card (r j).idx = 1 := by
    rw [show r j = u j from Function.update_of_ne hj ..]
    exact Fintype.card_unit
  have hc' : 1 < Fintype.card (r i).idx := by rw [he]; exact hc
  have h' : Partial π s i (r i).blocks L := by rw [he]; exact h
  by_contra hn
  let t j := (r j).blocks
  have hle := hm _ ⟨_, inferInstance, inferInstance, s.refine t, L, rfl,
    fun k => (r k.fst).pos k.snd, Partial.inv t hs' h', hn⟩
  rw [Fintype.card_congr Blocks.RefIdx.equiv, Fintype.card_sigma] at hle
  apply hle.not_gt
  rw [show Fintype.card ι = ∑ _j : ι, 1 from by simp]
  refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, hc'⟩
  intro j _
  by_cases hj : j = i
  · subst j; exact hc'.le
  · exact (hs' j hj).ge

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
