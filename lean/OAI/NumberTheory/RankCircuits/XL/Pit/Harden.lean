module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Shift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Crew
open Rotor Wash

variable {E : Face p} {R : Rotor E} {ι : Type} (S : Crew R ι)
variable [Finite ι]

lemma forge (d e : ℕ) (eq : d+1 = e)
    (l m : Word R.Slot)
    (hl : R.weight.mass l = d) (hm : R.weight.mass m = d)
    (u v : ℤ_[p]ˣ)
    (h : (u : ℤ_[p]) • stain p S.coord l - (v : ℤ_[p]) • stain p S.coord m ∈ S.I e) :
    Dye p R.weight S.coord l m := by
  refine ⟨hl.trans hm.symm,u⁻¹*v,?_⟩
  rw [hl,eq]
  have t := S.I.sm (↑u⁻¹) h
  rw [smul_sub,smul_smul,smul_smul,Units.inv_mul,one_smul] at t
  exact t

private def half (R : Rotor E) (n : E.NorthRow) (i : Idx) :=
  some (R.x i) :: R.tail n i

private lemma north_mass (R : Rotor E) (n : E.NorthRow) (i : Idx) :
    R.weight.mass (half R n i) = 8 := by
  have ht : R.weight.mass (R.tail n i) = R.wy i := by
    unfold tail
    split
    · rename_i h
      rw [Weight.mass_nil,wy,ite_eq_left h]
    · rw [Weight.mass_cons,Weight.mass_nil,add_zero]; rfl
  rw [half,Weight.mass_cons,ht]
  exact R.budget_up i

omit [Finite ι] in
private lemma north_half (n : E.NorthRow) (i : Idx) :
    ∃ u : ℤ_[p]ˣ, (u : ℤ_[p]) • stain p S.coord (half R n i) = S.x i * S.y i := by
  rw [half,stain_cons,drop_some]
  unfold tail
  split
  · rename_i h
    refine ⟨(R.unit_block h).unit, ?_⟩
    rw [stain_nil,mul_one,y,S.ice_b h,mul_comm (S.x i),
      ← Algebra.smul_def,(R.unit_block h).unit_spec]
    rfl
  · exact ⟨1,by rw [stain_cons,stain_nil,mul_one,Units.val_one,one_smul]; rfl⟩

private lemma north_tie (n : E.NorthRow) :
    Dye p R.weight S.coord (half R n 0) (half R n 1) := by
  obtain ⟨u,hu⟩ := S.north_half n 0
  obtain ⟨v,hv⟩ := S.north_half n 1
  refine S.forge 8 9 rfl _ _ (north_mass ..) (north_mass ..) u (-v) ?_
  rw [Units.val_neg,neg_smul,sub_neg_eq_add,hu,hv]
  exact S.upper n

private lemma south_tie (n : E.SouthRow) :
    Dye p R.weight S.coord [some (R.w 0 (.inr n)),none]
      [some (R.x 1),some (R.w 1 (.inr n))] := by
  have u : IsUnit (2 : ℤ_[p]) := padic_unit_iff.mpr (by rw [map_ofNat]; exact two_ne E.odd)
  refine S.forge 20 21 rfl _ _ ?_ ?_ 1 u.unit ?_
  · rw [Weight.mass_cons,Weight.mass_cons,Weight.mass_nil,add_zero]
    change R.ww 0 + 6 = 20
    rw [ww,ite_eq_left rfl]
  · rw [Weight.mass_cons,Weight.mass_cons,Weight.mass_nil,add_zero]
    exact R.budget_down
  · simp only [stain_cons,stain_nil,mul_one,u.unit_spec,Units.val_one,one_smul]
    rw [Algebra.smul_def,map_ofNat]
    exact S.lower n

lemma sticks : R.floor.Stuck p R.weight S.coord := by
  rintro ⟨(_ | _),h⟩
  · exact S.south_tie h
  · exact S.north_tie h

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
