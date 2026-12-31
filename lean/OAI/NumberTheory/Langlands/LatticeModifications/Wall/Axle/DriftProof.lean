module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Spindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Approx

/-!
# Drifting the plumb center by Witt polynomial approximation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


open Spindle Filter Polynomial

theorem drift (S : Shape R) : DriftLaw S where
  eventually {F} t small ha s L p := by
    filter_upwards [eventually_all.mpr (fun j : S.Entry ↦
      eventually_approx_witt t small ha s L (val (S.full p.data) j))] with i hi
    choose w spec fit using hi
    have hw : val p.badge.data = inkMap (A := R.home) 0 ∘ w := Spindle.zero _ _ (by
      intro j
      rw [spec, ← p.red,S.full_map,val_map]
      rfl)
    intro D a draw
    refine ⟨⟨hub w,time w, ⟨((0:R.Coord R.home),p.badge.data),hw⟩,trail w⟩,
      ⟨time_open w,rfl,?_⟩, ?_⟩
    · intro A u z hu
      rw [draw]
      exact trail_zero w _ hw u z hu
    · intro u z hu
      change Agrees _ _ (S.full ((trail w).app (u,z)))
      rw [trail_full,Agrees,map_mul,map_mul]
      refine congrArg (· * _) (val_injective (funext fun j ↦ ?_))
      change core.proj R.p F.ring ((time w).app u) = _ at hu
      rw [val_map,val_map,full_entry,hu]
      exact Ideal.Quotient.eq.mpr (fit j)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
