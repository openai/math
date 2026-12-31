module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Plate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.SectorPrice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SwayFlat

/-! Ride greedy at no cost. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Spindle
open Code hiding Plane
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open Topology
variable {W : Bank N}



variable [PhaseLaws] [TorsionLaws] [Random.API] [Degree.EnergyAPI.{0}]

lemma Plate.fallback (d : Plate W s) {n} (hs : s.Valid) (e : Fin n ≃ s.ι) :
    Rides (fun _ => d) (hs.greedy e) 0 0 := by
  let F := hs.greedy e
  have hz : d.a.room.Isotope := d.iso
  apply d.rides (fun _ => le_rfl)
  intro p
  have sec : s.sector = d.a.room.sector := funext fun i => (d.a.sector i).symm
  have free (k) : d.par p (F.cut k) = 0 := by
    dsimp only [F,Sheet.Valid.greedy]
    rw [sec,Plate.par,Mosaic.par,Degree.smul_apply,Mosaic.degree_sup]
    simp [Mosaic.q,hz _ _]
  refine ⟨F.mass,0,0,F.sum_mass,by simp, by simp,fun i => ?_⟩
  simp [diag,form]
  change Sway _ (F.lo i) (F.hi i) 0 _ _ _
  have h1 : d.par p (F.lo i) = 0 := free _
  have h2 : d.par p (F.hi i) = 0 := free _
  exact Sway.flat (F.le i) (by rw [h1]; simp)
    (by simp [h1,h2]) (fun _ _ _ => by simp [h1]; exact hz.par_le ..)


end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
