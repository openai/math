module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Tint
public import OAI.NumberTheory.Langlands.FBLMSCell
import OAI.NumberTheory.Langlands.Row.FBLMSCellOps
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# From vocalist to ink on a pool
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open EN Lab Rack FB
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

/-- A valid vocalist. -/
structure Singer (R : RateAtlas K) (p : Nat.Primes) (C : Ac.{0})
    [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] extends Vocalist R p C where
  valid : toVocalist.Valid

namespace Singer

open Geometry.Langlands Langlands

variable (q : Singer R p C)

section
omit [LMS.CompletionTheory]

lemma len_wire (A : Lab K) : len C (win 1 (q.rep.wire A)) = 1 := by
  rw [← len_gen]
  exact q.valid.vocal.length A

lemma active (A : Lab K) : Active (q.rep.wire A) :=
  letI := q.valid.scalar
  active_of_pos (by rw [q.len_wire]; exact one_pos)

@[instance_reducible] def row (A : Lab K) := (q.active A).row

lemma dim (A : Lab K) : (q.row A).dim = 1 := q.len_wire A

def tandem (A B : Lab K) : (q.row A * q.row B).Iso (q.row (A.prod B)) :=
  ⟨q.rep.tensIso A B, rfl⟩

def relay {A B : Lab K} (g : Gate A B) : (q.row A).Iso (q.row B) :=
  ⟨q.rep.gate g, rfl⟩

end

variable {A B : Lab K}

def sing (x : State q.geo A) : system C (q.row A) :=
  (q.row A).asCell.symm (q.vocal.draw x)

lemma as_sing (x : State q.geo A) :
    (q.row A).asCell (q.sing x) = q.vocal.draw x :=
  Homeomorph.apply_symm_apply ..

lemma sing₀ (A : Lab K) : q.sing (A := A) 0 = 0 :=
  (q.row A).asCell.injective (by rw [as_sing, q.valid.vocal.cold, Row.asCell_zero])

lemma isometry : Isometry (q.sing (A := A)) := by
  apply Isometry.of_dist_eq
  intro x y
  have h := (q.row A).dist_asCell (q.sing x) (q.sing y)
  rw [as_sing,as_sing,q.dim,(q.valid.vocal.isometry _).dist_eq] at h
  simpa using h.symm

lemma panel : Panel (q.sing (A := A)) where
  cost x y b := by
    have h := callPayoff_displacement ((q.row A).asCell (q.sing y))
      ((q.row A).asCell (q.sing x)) b
    rw [← Row.asCell_shift, Row.gap_asCell,q.dim,one_mul,as_sing,as_sing,
      q.valid.vocal.disp,dist_comm] at h
    exact h.symm
  geo x y _ _ := q.isometry.interp x y _

lemma sing_pair (x : State q.geo A) (y : State q.geo B) :
    q.sing (x ⊗ₑ y) =
      (system C).act (q.tandem A B) ((system C).mul (q.sing x) (q.sing y)) := by
  apply (q.row _).asCell.injective
  apply EBT.Cell.ext
  rw [Row.val_asCell_act,Row.val_asCell_mul,as_sing,as_sing,as_sing,
    q.valid.vocal.tens,KitRep.fiber_tensIso]
  rfl

lemma sing_gate (g : Gate A B) (x : State q.geo A) :
    q.sing (push g x) = (system C).act (q.relay g) (q.sing x) := by
  apply (q.row _).asCell.injective
  apply EBT.Cell.ext
  rw [Row.val_asCell_act,as_sing,as_sing,q.valid.vocal.gate]
  rfl

lemma beam (b : RayBeam (State q.geo A)) {t u} (ht : 0 ≤ t) (hu : t ≤ u) :
    interp 0 (q.sing (b.point u)) (u⁻¹ * t) = q.sing (b.point t) := by
  rw [← div_eq_inv_mul, ← q.sing₀ A, ← q.isometry.interp,
    ← b.dir_ray ht, ← b.dir_ray (ht.trans hu), b.dir.interp_ray_div _ ht hu]

variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {P : Pool}

def ink (v : Season Ω (system C) P) : Ink P q.geo where
  bright u := ∀ s, Tint v s (fun x => q.sing (u x))
  congr e h s := (h s).congr (fun x hx => congrArg _ (e x hx))
  beam b s :=
    (tint_H s (fun h => interp 0 (q.sing (b.point P.top)) (fraction P h))
      (fun _ _ a => (v.data a).mark_level _)).congr fun _ hx =>
      q.beam b (P.pos hx).le (P.bound hx)
  gate g _ h s := ((h s).act (q.relay g)).congr fun _ _ => (q.sing_gate ..).symm
  pair h k s := (((h s).mul (k s)).act (q.tandem ..)).congr fun _ _ => (q.sing_pair ..).symm

end Singer

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
