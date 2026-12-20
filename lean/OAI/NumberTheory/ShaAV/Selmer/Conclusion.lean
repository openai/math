module

public import OAI.NumberTheory.ShaAV.Statement.Selmer
public import OAI.NumberTheory.ShaAV.Descent.Interfaces
public import OAI.NumberTheory.ShaAV.Pow.API
import OAI.NumberTheory.ShaAV.Selmer.Galois
import OAI.NumberTheory.ShaAV.Selmer.Algebra


public section

namespace SAV.Selmer

theorem conclude [MW] [ShaFinite] [PowAPI] : Corollary1_10 := by
  intro k _ _ A K _ _ _ p _
  have := MW.fg A K
  refine ⟨this, A.torsion_selInf K p, A.existsUnique_kummerFormula K p,
    A.existsUnique_galoisFormula K p, ?_⟩
  intro κ ρ h g
  have := ShaFinite.finite A K
  have := h.finite_quotient
  have hi := h.injective
  refine ⟨hi, greatest_range κ, this, corank_of_embedding κ hi,
    LinearEquiv.ofBijective (compareTate κ) (bijective_compareTate κ hi),
    compareTate_tmul κ, ?_⟩
  intro σ v
  rw [g.eq σ]
  exact map_compareTate κ _ _ (h.natural h σ.toAlgHom) v

end SAV.Selmer
