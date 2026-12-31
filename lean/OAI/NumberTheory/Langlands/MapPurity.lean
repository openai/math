module

public import OAI.NumberTheory.Langlands.WD.Map
public import OAI.NumberTheory.Langlands.WDPurity
import OAI.NumberTheory.Langlands.WD.MapFiltration
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.RootsMap

/-!
# Purity and scalar extension
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {k l W : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [IsAlgClosed k] [IsAlgClosed l]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {s : Scale k} {t : Scale l} {w : ℝ}
  (σ : k →+* l)

omit [CharZero k] [CharZero l] in
theorem FRep.weighs_map_iff (X : FRep k W)
    (h : ∀ x r, t.hasNorm (σ x) r ↔ s.hasNorm x r) :
    (X.map σ).Weighs t w ↔ X.Weighs s w := by
  simp only [Weighs, roots_map, Multiset.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, h]

namespace WD

theorem pureFor_map_iff (D : WD k W)
    (h : ∀ x r, t.hasNorm (σ x) r ↔ s.hasNorm x r) :
    (D.map σ).PureFor t w ↔ D.PureFor s w := by
  refine forall_congr' fun j => Iff.trans ?_ ((D.gr j).weighs_map_iff σ h)
  unfold FRep.Weighs
  rw [(D.map_gr σ j).roots]

theorem pure_map_iff (D : WD k W) : (D.map σ).Pure w ↔ D.Pure w :=
  pureFor_map_iff σ D (fun _ _ => hasAllNorm_map_iff σ)

theorem Pure.map {D : WD k W} (h : D.Pure w) : (D.map σ).Pure w :=
  (D.pure_map_iff σ).mpr h

end WD
end OAI.NumberTheory.Langlands
