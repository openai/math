module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Bfold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

abbrev Pane (R : Type) := Matrix (Fin 2) (Fin 2) R

/-- Regular, nonsingular companion data. -/
@[ext]
structure Reed (R : Type) [CommRing R] where
  a : R
  b : R
  unit : IsUnit a
  sep : IsUnit (b^2 + 4*a)

namespace Reed

variable (p : Reed R)

def map (j : R →+* S) : Reed S where
  a := j p.a
  b := j p.b
  unit := p.unit.map j
  sep := by simpa [map_ofNat] using p.sep.map j

@[simp] theorem map_a (j : R →+* S) : (p.map j).a = j p.a := rfl
@[simp] theorem map_b (j : R →+* S) : (p.map j).b = j p.b := rfl

def mat : GL2 R := ⟨0,p.a,1,p.b, by simpa using p.unit⟩

theorem traceDet_mat : traceDet p.mat = (p.b,-p.a) := by
  simp [traceDet,GL2.val_det,mat]

theorem map_mat (j : R →+* S) : GL2.map j p.mat = (p.map j).mat := by
  ext <;> simp [mat]

/-- Description via first column. -/
theorem column {x : Pane R} (h : Commute x (GL2.mat p.mat)) :
    x 0 1 = p.a * x 1 0 ∧ x 1 1 = x 0 0 + p.b * x 1 0 := by
  constructor
  · simpa [Matrix.mul_apply,Fin.sum_univ_two,mat] using congrArg (fun y => y 0 0) h.eq
  · simpa [Matrix.mul_apply,Fin.sum_univ_two,mat] using congrArg (fun y => y 1 0) h.eq

theorem commute {x y : GL2 R} (hx : Commute x p.mat) (hy : Commute y p.mat) :
    Commute x y := by
  obtain ⟨xb,xd⟩ := p.column (hx.map GL2.mat)
  obtain ⟨yb,yd⟩ := p.column (hy.map GL2.mat)
  simp only [GL2.mat_01,GL2.mat_10,GL2.mat_11,GL2.mat_00] at *
  unfold Commute SemiconjBy
  ext <;> simp [xb,xd,yb,yd] <;> ring

theorem zero_of_trace {x : Pane R} (h : Commute x (GL2.mat p.mat))
    (ht : x.trace = 0) (hs : (x * GL2.mat p.mat).trace = 0) : x = 0 := by
  obtain ⟨xb,xd⟩ := p.column h
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, mat, xb,xd] at ht hs
  have xa : x 0 0 = 0 := p.sep.mul_right_inj.mp (by
    linear_combination (2*p.a+p.b^2) * ht - p.b * hs)
  have xc : x 1 0 = 0 := p.sep.mul_right_inj.mp (by
    linear_combination 2 * hs - p.b * ht)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xa,xb,xc,xd]

def torus : Subgroup (GL2 R) where
  carrier := {x | Commute x p.mat}
  one_mem' := Commute.one_left _
  mul_mem' := Commute.mul_left
  inv_mem' := Commute.inv_left

theorem mem {x} : x ∈ p.torus ↔ Commute x p.mat := Iff.rfl

instance : CommGroup p.torus :=
  { (inferInstance : Group p.torus) with
    mul_comm := fun x y => Subtype.ext (p.commute x.2 y.2).eq }

def inc (j : R →+* S) : p.torus →* GL2 S :=
  (GL2.map j).comp p.torus.subtype

theorem closed [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    IsClosed (p.torus : Set (GL2 R)) :=
  isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

instance [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace p.torus := p.closed.locallyCompactSpace

end Reed

end OAI.NumberTheory.RankCircuits.LT.Geo
