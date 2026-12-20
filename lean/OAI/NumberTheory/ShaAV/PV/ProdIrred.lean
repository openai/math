module
public import OAI.NumberTheory.ShaAV.PV.ProdMap
import OAI.NumberTheory.ShaAV.Poincare.Irreducible

/-! # Irreducibility of the Segre product -/

public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

open Set

theorem irred_prod (X Y : PV) (h : X.Irred) (k : Y.Irred) : (X.prod Y).Irred := by
  letI := X.top
  letI := Y.top
  letI : TopologicalSpace (X × Y) := (X.prod Y).top
  change IrreducibleSpace (X × Y)
  rw [irreducibleSpace_def]
  have e : (image2 Prod.mk univ univ : Set (X × Y)) = ⊤ := by ext; simp
  rw [← e]
  exact isIrreducible_image2 ((irreducibleSpace_def X).mp h) ((irreducibleSpace_def Y).mp k) _
    (fun x => ((Reg.const Y X x).pair (Reg.id Y)).continuous)
    (fun y => ((Reg.id X).pair (Reg.const X Y y)).continuous)

end SAV.PV
