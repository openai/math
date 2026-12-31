module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Detect.DetectFamily
public import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Assembly consequence of detection

Two views of one system, each exhibiting an assembly. Suppose δ preserves K on V.
Provided the rank estimate and that μ observes fibers exactly, δ preserves the kernel on
μ at Ω too (identified with K' Ω by resolution). Allow coordinate isomorphisms.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Detect

open scoped Ac

variable {C E S : Ac} [Abel E] [Measured E] [LengthComplete E]
variable {M : Type*} [GeneralizedBooleanAlgebra M] {Ω : M}
variable (μ V : AF C E) (w : AF S C) {B : C} {Y : S} (f : M → Mor (w Y) B)
variable (δ : IsoA (w Y) (w Y))

theorem kernel_preserved
    {D : ℝ} (hD : 0 ≤ D) (e : ∀ d, Estimate μ V w B d D)
    {X X' : E} (v : IsoA X (V (w Y))) (u : IsoA X' (μ (w Y)))
    {K : M → Sb X} {q : M → ℝ}
    (r : Assembly Ω K q (fun i => v.hom ≫ₐ V.map (f i)))
    {K' : M → Sb X'} {q' : M → ℝ}
    (s : Assembly Ω K' q' (fun i => u.hom ≫ₐ μ.map (f i)))
    (res : Resolves K')
    {U : C} (a : Mor U (w Y)) (z : a ≫ₐ f Ω = 0)
    (ex : ExactA (μ.map a) (μ.map (f Ω)))
    (fix : ∀ i, ((v.hom ≫ₐ V.map δ.hom) ≫ₐ v.inv).push (K i) = K i) :
    ((u.hom ≫ₐ μ.map δ.hom) ≫ₐ u.inv).push (K' Ω) = K' Ω := by
  -- Factor on V by assembly.
  let b i := v.hom ≫ₐ V.map (f i)
  let d := act b b ((v.hom ≫ₐ V.map δ.hom) ≫ₐ v.inv)
  let g i := δ.hom ≫ₐ f i
  have fac i : V.map (f i) ≫ₐ d = V.map (g i) := by
    apply v.hom_epic.cancel.mp
    simpa [d, b, g] using r.comm r (fun j => (fix j).le) i
  have gen : ⨆ i, (V.map (f i)).range = ⊤ :=
    r.generates _ fun i =>
      (Mor.range_seq_le ..).trans (le_iSup (fun i => (V.map (f i)).range) i)
  -- Use the estimate, then exactness on μ.
  have ker : (μ.map (f Ω)).ker ≤ (μ.map (g Ω)).ker := by
    rw [← ex.range, Mor.range_le_ker_iff, ← μ.map_seq]
    exact detects_zero hD (e d) f g fac Ω a z gen
  apply (len_faithful E).sb_eq
  · rw [Mor.push_le_iff, ← s.ker_eq res le_rfl, ← Mor.ker_seq]
    simpa [g, Mor.ker_seq] using u.hom.pull_mono ker
  · apply (len E).sb_push_monic
    exact ((u.trans (μ.iso δ)).trans u.symm).hom_monic

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Detect
