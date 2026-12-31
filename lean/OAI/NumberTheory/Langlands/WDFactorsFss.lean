module

public import OAI.NumberTheory.Langlands.WD.WDArtinDefs
public import OAI.NumberTheory.Langlands.FRep.FssWeil
import OAI.NumberTheory.Langlands.FssMore
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.WD.WDArtin

/-!
# WD Euler factor and conductor under Frobenius semisimplification
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree UpperRam

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]

namespace FRep

variable {X : FRep k W}

theorem ρ_fss_of_deg_zero (hx : X.OpenKer) {g : W} (hg : deg g = 0) :
    (X.fss hx).ρ g = X.ρ g :=
  Jordan.ss_eq_self.mpr ((hx.semisimple_ρ_iff _).mpr (.inl hg))

omit [CharZero k] in
theorem OpenKer.fixed (hx : X.OpenKer) (S : Subgroup W) [S.Normal] :
    (X.fixed S).OpenKer := hx.sub _

theorem fixed_fss (hx : X.OpenKer) (S : Subgroup W) [S.Normal] (hs : S ≤ inertia W) :
    (X.fss hx).fixed S = (X.fixed S).fss (hx.fixed S) := by
  have h : (X.fss hx).fixedSubrep S = hx.lift (X.fixedSubrep S) := by
    ext x
    change x ∈ (X.fss hx).fixedSubmodule S ↔ x ∈ X.fixedSubmodule S
    rw [mem_fixedSubmodule, mem_fixedSubmodule]
    exact forall_congr' fun g => forall_congr' fun hg => by rw [ρ_fss_of_deg_zero hx (hs hg)]
  unfold FRep.fixed
  rw [fss_sub, h]

@[simp] theorem swan_fss [UpperRam W] (hx : X.OpenKer) : (X.fss hx).swan = X.swan := by
  have : (X.fss hx).ramCodim = X.ramCodim := by
    funext r
    unfold ramCodim
    rw [← dim_fixed, fixed_fss hx _ (ram_le W _), dim_fss, dim_fss, dim_fixed]
  rw [swan, swan, this]

end FRep

namespace WD

variable (D : WD k W)

theorem openKer_eulerPart : D.eulerPart.OpenKer :=
  D.openKer_ker.fixed _

theorem eulerPart_fss : D.fss.eulerPart = D.eulerPart.fss D.openKer_eulerPart := by
  rw [eulerPart, ker_fss]
  exact FRep.fixed_fss _ _ le_rfl

@[simp] theorem dim_eulerPart_fss : D.fss.eulerPart.dim = D.eulerPart.dim := by
  rw [eulerPart_fss, FRep.dim_fss]

@[simp] theorem unramified_fss : D.fss.Unramified ↔ D.Unramified := by
  rw [unramified_iff, dim_eulerPart_fss, r_fss, FRep.dim_fss, unramified_iff]

@[simp] theorem eulerRoots_fss : D.fss.eulerRoots = D.eulerRoots := by
  rw [eulerRoots, eulerPart_fss, FRep.roots_fss]
  rfl

@[simp] theorem euler_fss : D.fss.euler = D.euler := by
  rw [euler, eulerPart_fss, FRep.euler, FRep.charpoly_fss]
  rfl

@[simp] theorem artin_fss [UpperRam W] : D.fss.artin = D.artin := by
  rw [artin, artin, dim_eulerPart_fss, r_fss, FRep.dim_fss, FRep.swan_fss]

/-- Corollary to the adjacent-weights splitting (or any splitting after F-ss). -/
theorem factors_fss_pi [UpperRam W] {ι : Type} [Fintype ι] (p : ι → WD k W)
    (h : D.fss.Iso (pi fun i => (p i).fss)) :
    D.euler = ∏ i, (p i).euler ∧ D.artin = ∑ i, (p i).artin :=
  ⟨by simpa using h.euler, by simpa using h.artin⟩

namespace Class

variable (x : Class k W)

@[simp] theorem unramified_fss : x.fss.Unramified ↔ x.Unramified := by
  cases x; rw [← cl_fss]; simp only [unramified_cl, WD.unramified_fss]

@[simp] theorem eulerRoots_fss : x.fss.eulerRoots = x.eulerRoots := by
  cases x; rw [← cl_fss]; simp only [eulerRoots_cl, WD.eulerRoots_fss]

@[simp] theorem euler_fss : x.fss.euler = x.euler := by
  cases x; rw [← cl_fss]; simp only [euler_cl, WD.euler_fss]

@[simp] theorem artin_fss [UpperRam W] : x.fss.artin = x.artin := by
  cases x; rw [← cl_fss]; simp only [artin_cl, WD.artin_fss]

end Class
end WD
end OAI.NumberTheory.Langlands
