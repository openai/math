module

public import OAI.NumberTheory.Langlands.Shutter.Basic

/-! Identifying an idempotent. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Shutter
open scoped Ac

variable {C : Ac} [Abel C] {X : C}

lemma twice (s : Shutter X) : s.iris ≫ₐ s.iris = s.iris := by
  apply Mor.ext; intro x
  rw [Mor.seq_apply]
  exact s.iris_self.mpr (s.iris_mem _)

lemma identify (s : Shutter X) {f : Mor X X} (h : f ≫ₐ f = f)
    (l : f.range = s.lit) (d : f.ker = s.dim) : s.iris = f := by
  apply Mor.ext; intro x
  have e : f (f x) = f x := by rw [←Mor.seq_apply,h]
  have r : s.iris (f x) = f x :=
    s.iris_self.mpr (by rw [←l]; exact ⟨_,rfl⟩)
  have u : x - f x ∈ s.dim := by
    rw [←d,Mor.mem_ker,Mor.map_sub,e, sub_self]
  rw [←r, ←sub_eq_zero,←Mor.map_sub]
  exact s.iris_zero.mpr u

end OAI.NumberTheory.Langlands.Shutter
