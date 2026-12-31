module

public import OAI.NumberTheory.Langlands.WD.MapBasic
import OAI.RepresentationTheory.Langlands.LinearBC.Intertwine

/-!
# Reflection of isomorphism under scalar extension
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WD

open RepresentationTheory.Langlands

variable {k l G : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [Group G] [TopologicalSpace G] [WeilDegree G]
  {X Y : WD k G}

theorem iso_baseChange_iff [Algebra k l] :
    (X.baseChange l).Iso (Y.baseChange l) ↔ X.Iso Y := by
  have : Infinite k := Infinite.of_injective Nat.cast (Nat.cast_injective (R := k))
  refine ⟨?_, Iso.baseChange l⟩
  rintro ⟨e⟩
  obtain ⟨u, hu⟩ := LinearBC.exists_equiv_of_baseChange
    (fun g : Option G => g.elim X.N X.r.ρ) (fun g => g.elim Y.N Y.r.ρ) e.r.toLinearEquiv
    (fun
      | none => LinearMap.ext e.map_N
      | some g => LinearMap.ext (e.intertwine g))
  exact ⟨.ofLinear u (fun g => DFunLike.congr_fun (hu (some g)))
    (DFunLike.congr_fun (hu none))⟩

theorem Iso.of_baseChange [Algebra k l]
    (h : (X.baseChange l).Iso (Y.baseChange l)) : X.Iso Y :=
  iso_baseChange_iff.mp h

theorem iso_map_iff {σ : k →+* l} :
    (X.map σ).Iso (Y.map σ) ↔ X.Iso Y :=
  letI := σ.toAlgebra
  iso_baseChange_iff (l := l)

theorem Iso.of_map {σ : k →+* l}
    (h : (X.map σ).Iso (Y.map σ)) : X.Iso Y :=
  iso_map_iff.mp h

end OAI.NumberTheory.Langlands.WD
