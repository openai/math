module

public import OAI.NumberTheory.Langlands.FRep.TensorIndDefs
public import OAI.NumberTheory.Langlands.InductionCycleFormula
import OAI.LinearAlgebra.Langlands.PermCycles.Trace

/-! # Character formula for tensor induction -/

public section

namespace OAI.NumberTheory.Langlands

open LinearAlgebra.Langlands RepresentationTheory.Langlands

section
variable {G H : Type*} [Group G] [Group H]

theorem exists_indCycles (f : H →* G) [f.range.FiniteIndex] (g : G) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (r : Fin n → G) (h : Fin n → H), IndCycles f g d r h := by
  obtain ⟨n, d, x, c⟩ := exists_permCycles (MulAction.toPermHom G (G ⧸ f.range) g)
  let s : CosetSection f := default
  refine ⟨_, d, s ∘ x, fun i ↦ s.cocycle (g ^ d i) (x i), c.pos, fun i ↦ ?_, ?_⟩
  · have e : g ^ d i • x i = x i := by
      simpa only [← map_pow] using! c.turn i
    simpa only [e] using! (s.mul_cocycle (g ^ d i) (x i)).symm
  · simpa only [← map_pow, Function.comp_apply, s.mk_mul_apply] using! c.bijective

end

namespace FRep

variable {k G : Type} {H : Type*} [Field k] [Group G] [Group H]
variable (X : FRep k H) {f : H →* G} [f.range.FiniteIndex]
variable (hf : Function.Injective f)

theorem char_tind_cycles {g : G} {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {r : ι → G} {h : ι → H} (c : IndCycles f g d r h) (s : CosetSection f := default) :
    (X.tind f hf s).char g = ∏ i, X.char (h i) := by
  have p : PermCycles (MulAction.toPermHom G (G ⧸ f.range) g) d (fun i ↦ ↑(r i)) := by
    refine ⟨c.pos, fun i ↦ ?_, ?_⟩
    · rw [← map_pow]
      change (↑(g ^ d i * r i) : G ⧸ f.range) = _
      rw [c.turn, coset_mul_apply]
    · simp only [← map_pow]
      exact c.bijective
  let M i (n : ℕ) := X.ρ (s.cocycle (g ^ n) ↑(r i))
  refine (p.trace (fun x ↦ X.ρ (s.cocycle g x)) M ?_ ?_).trans ?_
  · simp [M, s.cocycle_one hf]
  · intro i n
    simp only [M, pow_succ', s.cocycle_mul hf, map_mul, ← map_pow]
    rfl
  · exact Finset.prod_congr rfl fun i _ ↦ X.char_cocycle hf s (c.turn i)

theorem char_tind_congr (Y : FRep k H) (h : X.char = Y.char)
    (s t : CosetSection f := default) :
    (X.tind f hf s).char = (Y.tind f hf t).char := by
  funext g
  obtain ⟨_, _, _, _, c⟩ := exists_indCycles f g
  rw [char_tind_cycles _ _ c s, char_tind_cycles _ _ c t, h]

end FRep
end OAI.NumberTheory.Langlands
