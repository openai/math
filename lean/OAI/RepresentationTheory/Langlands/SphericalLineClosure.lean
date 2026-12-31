module

public import OAI.NumberTheory.Langlands.SphericalLine
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.HilbRep.Gelfand
import OAI.NumberTheory.Langlands.MGL.Elimination
import OAI.NumberTheory.Langlands.BasicTop

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

open MGL
open scoped InnerProductSpace

public theorem hasSphericalLine : HasSphericalLine := by
  constructor
  intro K _ _ _ n π hu hi x y hx hy hn
  refine HilbRep.gelfand hu hi contragredient.toMonoidHom continuous_contragredient ?_ hx hy hn
  intro v hv g
  have h {a b} (ha : a ∈ maxK n K) (hb : b ∈ maxK n K) (d) :
      ⟪v,π.ρ (a*d*b) v⟫_ℂ = ⟪v,π.ρ d v⟫_ℂ := by
    rw [π.ρ_mul, hv _ hb, π.ρ_mul, hu.inner_right, hv _ ((maxK ..).inv_mem ha)]
  change ⟪v, π.ρ (transpose g) v⟫_ℂ = _
  obtain ⟨a,b,d,rfl⟩ := exists_cartan_diag g
  have hd : transpose (diag d) = diag d :=
    Units.ext (by simp [val_transpose,val_diag])
  rw [transpose_mul,transpose_mul,hd,← mul_assoc,
    h (transpose_mem_maxK_ultra b.property) (transpose_mem_maxK_ultra a.property),
    h a.property b.property]

end OAI.RepresentationTheory.Langlands
