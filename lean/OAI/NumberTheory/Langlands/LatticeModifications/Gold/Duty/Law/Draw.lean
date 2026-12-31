module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

/-! # Elementary patch lemmas -/

@[expose] public section

noncomputable section
open Filter Set Topology
open scoped Classical

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

variable {S M Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
variable {D : Duty S M Λ} {f g : S → ℝ} (law : D.Law)

include law

lemma Law.comparable (hf : Flat f) (hg : Flat g) :
    ∃ u, D.pay f ≤ shift (D.pay g) u := by
  obtain ⟨C,h⟩ := hf
  obtain ⟨E,k⟩ := hg
  use -(-C-E)
  rw [← law.add ⟨_,k⟩]
  refine law.anti ((show Flat g from ⟨_,k⟩).add (.const _)) ⟨_,h⟩ (fun s ↦ ?_)
  linarith [(abs_le.mp (h s)).1, (abs_le.mp (k s)).2]

lemma Law.glue {ι : Type*} (J : Finset ι) (v : ι → S → ℝ) (hf : Flat f)
    (hv : ∀ i ∈ J, Flat (v i)) (hg : Flat g)
    {Y} (hy : Y ≤ D.pay f) (hp : ∀ i ∈ J, Y ≤ D.pay (v i))
    (hc : ∀ s, g s ≤ f s ∨ ∃ i ∈ J, g s ≤ v i s) :
    Y ≤ D.pay g := by
  induction J using Finset.induction generalizing f with
  | empty =>
    exact hy.trans (law.anti hg hf (fun s ↦ by simpa using hc s))
  | @insert i J _ h =>
    have fi := hv i (Finset.mem_insert_self ..)
    refine h (hf.max fi) (fun j w ↦ hv j (Finset.mem_insert_of_mem w)) ?_
      (fun j w ↦ hp j (Finset.mem_insert_of_mem w)) ?_
    · rw [law.high hf fi]
      exact le_inf hy (hp i (Finset.mem_insert_self ..))
    intro s
    rcases hc s with z|⟨j,jh,z⟩
    · exact .inl (le_max_of_le_left z)
    rcases Finset.mem_insert.mp jh with rfl|m
    · exact .inl (le_max_of_le_right z)
    · exact .inr ⟨j,m,z⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty
