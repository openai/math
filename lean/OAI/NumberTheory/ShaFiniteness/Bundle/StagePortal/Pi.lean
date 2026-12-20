module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Prod

/-! Finite product links. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal.Link
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} {P : StagePortal s C D}
variable {X Y Z : ObFam C} {x y z : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

variable {κ : Type} [Finite κ]
variable {A : κ → ObFam C} {a : κ → D.Obj} (k : ∀ j, P.Link (A j) (a j))

theorem exists_pi :
    ∃ p : P.Link (fun i => (C i).pi (fun j => A j i)) (D.pi a),
      ∀ j, p.map (k j) (fun i => eval (fun p => A p i) j) = eval a j := by
  classical
  let := Fintype.ofFinite κ
  have hb : s.Fits (fun i => (C i).pi (fun j => A j i)) :=
    (ScoreScale.Bound.sum (t := Finset.univ) fun j _ => (k j).bound).congr
      fun i => (vol_pi _).symm
  obtain ⟨z, ⟨n⟩⟩ := P.has hb
  let f := fun j => n.map (k j) (fun i => eval (fun p => A p i) j)
  let g := fun j => (k j).map n (fun i => single (fun p => A p i) j)
  have hs : ∑ j, (g j).comp (f j) = z.id := by
    unfold f g
    simp_rw [← map_comp]
    rw [← map_sum, ← n.map_id]
    refine congrArg _ (funext fun i => ?_)
    ext
    rw [Hom.sum_apply]
    exact sum_single _
  have hi : Function.Injective (Hom.pi f) := by
    intro u v h
    rw [← Obj.id_apply u, ← Obj.id_apply v, ← hs, Hom.sum_apply, Hom.sum_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (g j) (congrFun h j)
  have hj : Function.Surjective (Hom.pi f) := by
    intro u
    refine ⟨∑ j, g j (u j), funext fun j => ?_⟩
    rw [Hom.pi_apply, _root_.map_sum, Finset.sum_eq_single j]
    · have h : (f j).comp (g j) = (a j).id := by
        unfold f g
        rw [← map_comp, ← (k j).map_id]
        exact congrArg _ (funext fun i => Hom.ext (single_apply_same (A := fun p => A p i) j))
      exact DFunLike.congr_fun h _
    · intro j' _ hne
      have h : (f j).comp (g j') = 0 := by
        unfold f g
        rw [← map_comp, ← (k j').map_zero (k j)]
        exact congrArg _ (funext fun i => Hom.ext (single_apply_of_ne (A := fun p => A p i) (Ne.symm hne)))
      exact DFunLike.congr_fun h _
    · simp
  let e : z ≅ₒ D.pi a := ⟨Hom.pi f, hi, hj⟩
  refine ⟨n.relink e, fun j => ?_⟩
  ext u
  obtain ⟨v,rfl⟩ := e.surjective u
  exact n.map_from_relink_apply ..

def pi : P.Link (fun i => (C i).pi (fun j => A j i)) (D.pi a) :=
  (exists_pi k).choose

@[simp] theorem map_eval (j) :
    (pi k).map (k j) (fun i => eval (fun p => A p i) j) = eval a j :=
  (exists_pi k).choose_spec j

theorem map_pi (f : ∀ j, X.Arrow (A j)) :
    l.map (pi k) (fun i => Hom.pi (fun j => f j i)) =
      Hom.pi (fun j => l.map (k j) (f j)) := by
  apply Hom.ext
  intro u
  funext j
  change eval a j (l.map (pi k) (fun i => Hom.pi (fun p => f p i)) u) = _
  rw [← map_eval k, ← map_comp_apply]
  rfl

theorem map_piMap {B : κ → ObFam C} {b : κ → D.Obj}
    (k' : ∀ j, P.Link (B j) (b j)) (f : ∀ j, (A j).Arrow (B j)) :
    (pi k).map (pi k') (fun i => Hom.piMap (fun j => f j i)) =
      Hom.piMap (fun j => (k j).map (k' j) (f j)) := by
  unfold Hom.piMap
  rw [map_pi]
  congr 1
  funext j
  rw [(pi k).map_comp (k j), map_eval]

theorem map_single [DecidableEq κ] (j) :
    (k j).map (pi k) (fun i => single (fun p => A p i) j) = single a j := by
  apply Hom.ext
  intro u
  funext j'
  change eval a j' ((k j).map (pi k) (fun i => single (fun p => A p i) j) u) = _
  rw [← map_eval k, ← map_comp_apply]
  rcases eq_or_ne j' j with rfl | h
  · rw [single_apply_same]
    have g : (fun i => (eval (fun p => A p i) j').comp (single _ j')) =
        (fun i => (A j' i).id) :=
      funext fun i => Hom.ext (single_apply_same (A := fun p => A p i) j')
    rw [g, map_id, Obj.id_apply]
  · rw [single_apply_of_ne h]
    have g : (fun i => (eval (fun p => A p i) j').comp (single (fun p => A p i) j)) =
        (fun _ => 0) :=
      funext fun i => Hom.ext (single_apply_of_ne (A := fun p => A p i) h)
    rw [g, map_zero]; rfl

private theorem pi_eq {C : Stage} {κ : Type} [Fintype κ] {a : κ → C.Obj}
    (U : ∀ j, (a j).Cut) :
    Cut.pi U = Finset.univ.inf (fun j => (eval a j).comap (U j)) := by
  exact eq_of_forall_le_iff fun V => by
    simp only [Finset.le_inf_iff, Finset.mem_univ, forall_true_left]
    exact ⟨fun h j _ ha => Cut.mem_pi.mp (h ha) j,
      fun h _ ha => Cut.mem_pi.mpr fun j => h j ha⟩

theorem cut_finset_inf {ι : Type*} (t : Finset ι) (U : ι → X.Cuts) :
    l.cut (fun i => t.inf (fun j => U j i)) = t.inf (fun j => l.cut (U j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp_rw [Finset.inf_insert, cut_inf, ih]

theorem cut_pi (U : ∀ j, (A j).Cuts) :
    (pi k).cut (fun i => Cut.pi (fun j => U j i)) =
      Cut.pi (fun j => (k j).cut (U j)) := by
  let := Fintype.ofFinite κ
  simp_rw [pi_eq]
  rw [cut_finset_inf]
  congr 1
  funext j
  rw [(pi k).cut_comap (k j), map_eval]

end OAI.NumberTheory.ShaFiniteness.StagePortal.Link
