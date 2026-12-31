module

import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.Fixed
public import OAI.NumberTheory.Langlands.LatticeModifications.GD

/-! # Splitting rank-one jets -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space Matrix

section
variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]

def diagMat : MatFamily 1 (E × Fin n) R →* MatFamily n E R where
  toFun f e := diagonal fun i => f (e,i) 0 0
  map_one' := by funext; simp
  map_mul' f g := by funext e; simp [diagonal_mul_diagonal, Matrix.mul_apply]

def combine : Gauge 1 (E × Fin n) R →* Gauge n E R where
  toFun g := Gauge.ofMatrix (diagMat (Gauge.matrix g)) (diagMat (Gauge.matrix g⁻¹))
    (by rw [← map_mul, Gauge.matrix_mul_matrix_inv,map_one])
    (by rw [← map_mul, Gauge.matrix_inv_mul_matrix,map_one])
  map_one' := Gauge.matrix_injective (by simp)
  map_mul' _ _ := Gauge.matrix_injective (by simp)

lemma combine_aut (g : Gauge 1 (E × Fin n) R) (x : Fin n → R) (e : E) (i : Fin n) :
    (fun _ => MatUnit.aut (combine g e) x i) =
      MatUnit.aut (g (e,i)) (fun _ => x i) := by
  funext j
  have : j = 0 := Subsingleton.elim ..
  subst j
  rw [MatUnit.aut_apply, MatUnit.aut_apply]
  change (diagonal _ *ᵥ _) _ = _
  rw [mulVec_diagonal]
  simp [mulVec,dotProduct,Gauge.matrix_apply]

lemma combine_map (f : R →+* S) (g : Gauge 1 (E × Fin n) R) :
    combine (Gauge.map f g) = Gauge.map f (combine g) := by
  refine Gauge.matrix_injective ?_
  ext e i j
  change diagonal (fun t => f (Gauge.matrix g (e,t) 0 0)) i j =
    f (diagonal (fun t => Gauge.matrix g (e,t) 0 0) i j)
  by_cases i = j <;> simp_all

variable {p : ℕ} [Fact p.Prime] {l : ℕ∞}
section
variable [ZeroCast R p] [PerfectRing R p]
  (L : Lines p n E R) (g g' : Gauge 1 (E × Fin n) (Ghost p R))

lemma combine_gauge (e : E) :
    Lat.gauge (combine g e) (split 0 L e) = Lat.diag (fun i => Lat.gauge (g (e,i)) (L (e,i))) := by
  refine Lat.ext (Submodule.ext fun x => ?_)
  rw [split_zero, Lat.gauge, Lat.mem_transport_iff, Lat.mem_diag, Lat.mem_diag]
  refine forall_congr' fun i => ?_
  rw [Lat.gauge, Lat.mem_transport_iff]
  have h := combine_aut g⁻¹ x e i
  rw [map_inv,Pi.inv_apply,map_inv,Pi.inv_apply,map_inv] at h
  exact iff_of_eq (congrArg _ h)

lemma combine_same (h : Lats.SameJet l L g g') :
    Lats.SameJet l (split 0 L) (combine g) (combine g') := by
  intro e
  constructor
  · rw [combine_gauge,combine_gauge]
    exact congrArg Lat.diag (funext fun i => (h (e,i)).tgt)
  · intro m hm x hx
    rw [split_zero,Lat.mem_diag] at hx
    rw [combine_gauge, Lat.shrink_diag,Lat.mem_diag]
    intro i
    convert (h (e,i)).sub m hm _ (hx i)
    rw [← combine_aut,← combine_aut]
    rfl
end

end
variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) (l : ℕ∞)
open isoJet

def combineJet : isoJet p k 1 (E × Fin n) l ⟶ isoJet p k n E l :=
  lift (fun L g => isoJet.pt l (split 0 L) (combine g))
    (by intros; rw [split_map,combine_map,map_pt])
    (fun h => pt_same (combine_same _ _ _ h))

variable [Finite E]

lemma combine_src :
    combineJet p k n E l ≫ src .. = src .. ≫ input p k n E :=
  isoJet.hom_ext fun A _ L g => by
    rw [combineJet,input,Space.comp_app,lift_pt,Space.comp_app,src_pt,src_pt,splitMap_pt]

lemma combine_tgt :
    combineJet p k n E l ≫ tgt .. = tgt .. ≫ input p k n E :=
  isoJet.hom_ext fun A _ L g => by
    rw [combineJet,input,Space.comp_app,lift_pt,Space.comp_app,tgt_pt,tgt_pt,splitMap_pt]
    refine congrArg _ (funext fun e => ?_)
    rw [split_zero]
    exact combine_gauge ..


set_option backward.isDefEq.respectTransparency.types false in
lemma combine_joint :
    joint .. ≫ combineJet p k n E l =
    isoJet.comp (pb.fst .. ≫ combineJet p k n E l) (pb.snd .. ≫ combineJet p k n E l)
      (by rw [Category.assoc, Category.assoc,combine_src,combine_tgt,← Category.assoc,
            (pb.isPullback _ _).w,Category.assoc]) := by
  apply joint_ext
  intro A _ L a b e
  simp [combineJet,isoJet.comp_app,follow_pt_eq]

/-- Direct sum on jet groupoids. -/
public def inputGD :
    GD.Map (gd p k 1 (E × Fin n) l) (gd p k n E l) (input p k n E) where
  arr := combineJet p k n E l
  src a := congrArg (·.app a) (combine_src ..)
  tgt a := congrArg (·.app a) (combine_tgt ..)
  comp a b h := congrArg (·.app ⟨(a,b),h⟩) (combine_joint ..)


/-- Sum of arrows of lines is induced by diagonal gauge. -/
public lemma inputGD_pt {A : CommAlgCat.{0} k} [PerfectRing A p]
    (L : Lines p n E A) (g : Gauge 1 (E × Fin n) (Ghost p A)) :
    ∃ b : Gauge n E (Ghost p A),
      (∀ e, (b e).val = diagonal (fun i => (g (e,i)).val 0 0)) ∧
      (inputGD p k n E l).arr.app (isoJet.pt l L g) = isoJet.pt l (split 0 L) b ∧
      ∀ D, (split D L).gauge b = split D (Lats.gauge g L) := by
  refine ⟨combine g,fun _ => rfl,?_,?_⟩
  · change (combineJet ..).app (isoJet.pt l L g) = _
    rw [combineJet,lift_pt]
  · intro D
    funext e
    have ed : split D L e = split 0 (twistLines D L) e := (split_zero ..).symm
    rw [Lats.gauge,ed,combine_gauge,split]
    exact congrArg Lat.diag (funext fun _ => (Lat.shrinkHom_gauge _).shrink _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
