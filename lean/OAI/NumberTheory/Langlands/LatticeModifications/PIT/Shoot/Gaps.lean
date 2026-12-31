module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade

/-!
# Arrow germ zero without word inclusion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT

open Filter Supply

theorem Shoot.outside {I : Type} {M : Machine I} {a b : Grain M.N}
    (f : Shoot M a b) {U : UFrame I}
    (h : ∀ᶠ i in U.f, ∃ k, (M.R i).On k) (s : ¬ ∀ᶠ i in U.f, a.w i ⊆ b.w i) :
    Shoot.Same U f 0 := by
  filter_upwards [h, Ultrafilter.eventually_not.mpr s] with i hi si
  obtain ⟨k,hk⟩ := hi
  have n := hk (deg (b.w i) - deg (a.w i)) (by
    rintro ⟨w,-,e⟩
    exact si (deg_cat ((eq_sub_iff_add_eq).mp e)).right)
  exact ((M.bench i).F.map_isZero ((tLeft _).map_isZero n)).eq_to (f.val i).arr

end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
