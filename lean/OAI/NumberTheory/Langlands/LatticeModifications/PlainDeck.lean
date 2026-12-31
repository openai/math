module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

/-!
# Bare dock recipe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT

namespace Supply.Face

/-- No yaws, white widths and orthant board. -/
def plainHead (F : Face) : PIT.Heading Idle F where
  label x _ := F.pack x
  cone := Lab.orthant F
  eff _ := True
  live x _ := F.White x

theorem plainHead_valid (F : Face) : F.plainHead.Valid F where
  finite := inferInstance
  zero := trivial
  add _ _ := trivial
  label_add _ _ _ _ := rfl
  surj z := ⟨_,0,F.supports_extend z,F.pack_extend z⟩
  live_of_pos {x} _ s h := by
    have k (c) (mc : c ∈ F) : 0 < x c := by
      exact_mod_cast (show (0:ℝ) < (x c:ℝ) from h ⟨c,mc⟩)
    refine ⟨s,?_,?_⟩
    · intro c; by_cases m : c ∈ F
      · exact (k c m).le
      · rw [s c m]; exact le_rfl
    · intro i m
      obtain ⟨⟨i,j⟩,mj,rfl⟩ := Finset.mem_image.mp m
      exact ⟨j,k _ mj⟩
  live_add {x _ y _} s t := by
    change F.White x at s
    change F.White y at t
    refine ⟨?_,add_nonneg s.nonneg t.nonneg,?_⟩
    · intro c m; simp [s.supports c m,t.supports c m]
    · intro i m
      obtain ⟨j,h⟩ := s.positive i m
      exact ⟨j,add_pos_of_pos_of_nonneg h (t.nonneg _)⟩
  bright h := ⟨h,trivial⟩
end Supply.Face

namespace Theme.Scenery

variable {I : Type} {S : Theme I} (s : S.Scenery) (x : S.Records) (U : UFrame I) (F : Face)

@[instance_reducible]
def wharf (g : Guard (s.machine x)) : Wharf (s.machine x) where
  st := x.station U F
  roles := s.rolesTest
  region := s.regionTest
  guard := g

/-- Bare tester recipe from orders and a guard. -/
@[instance_reducible]
def decree (g : Guard (s.machine x)) (o : Orders (s.machine x) Idle) :
    Edict (s.machine x) Idle F where
  toWharf := s.wharf x U F g
  toOrders := o
  head := F.plainHead

end Theme.Scenery
end OAI.NumberTheory.Langlands.LatticeModifications
