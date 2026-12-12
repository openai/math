module

public import OAI.NumberTheory.Transcendence.MixedTate.Plane.Spec
import OAI.NumberTheory.Transcendence.MixedTate.Plane.Motion
import OAI.NumberTheory.Transcendence.MixedTate.Plane.Dense
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
import Mathlib.GroupTheory.Commutator.Finite
import Mathlib.Topology.Algebra.Group.Units

/-!
# Proof of plane genericity
-/

open Matrix
open scoped commutatorElement

namespace OAI.NumberTheory.Transcendence.MixedTate.Plane

open Groups

variable {ι : Type} {X : ι → HSys (Fin 2)}

lemma perfect [Finite ι] : ⁅special ι, special ι⁆ = special ι := by
  have e : commutator (SpecialLinearGroup (Fin 2) ℂ) = ⊤ :=
    SL2.commutator_eq_top (a := 2) (by norm_num) (by norm_num)
  rw [commutator_def] at e
  unfold special
  simp only [Subgroup.commutator_pi_pi_of_finite, MonoidHom.range_eq_map, ← Subgroup.map_commutator,
    e]

lemma Independent.special_le_deep [Finite ι] (h : Independent X) (k : ℕ) :
    special ι ≤ ((derivedSeries Moves k).map (family X)).topologicalClosure := by
  induction k with
  | zero =>
    refine h.special_le (Subgroup.isClosed_topologicalClosure _) (fun σ t =>
      Subgroup.le_topologicalClosure _ ⟨FreeGroup.of (σ,t),by simp,?_⟩)
    exact funext (fun i => act_of (X i) _)
  | succ k ih =>
    rw [← perfect, derivedSeries_succ, Subgroup.map_commutator]
    refine Subgroup.commutator_le.mpr (fun a ha b hb => ?_)
    refine map_mem_closure₂ ?_ (ih ha) (ih hb) (Subgroup.commutator_le.mp le_rfl)
    change Continuous (fun x : (ι → GL2) × (ι → GL2) => x.1 * x.2 * x.1⁻¹ * x.2⁻¹)
    fun_prop

lemma Independent.sl_mem (h : Independent X) (i : ι)
    (g : GL2) (he : g.val.det = 1) :
    g ∈ (X i).mt id := by
  have h' : Independent (fun _ : Unit => X i) := by
    obtain ⟨u,hu,hp⟩ := h.planes
    exact ⟨⟨u,hu,fun _ => hp i⟩,fun _ _ _ hf h1 h2 =>
      ⟨Subsingleton.elim ..,(h.hom i i _ hf h1 h2).2⟩⟩
  let G := ((X i).mt id).comap (Pi.evalMonoidHom (fun _ => GL2) ())
  have incl : special Unit ≤ G :=
    h'.special_le (((X i).zClosed_mt id).isClosed_euclidean.preimage
      (show Continuous (fun g : Unit → GL2 => g ()) from continuous_apply _)) (fun σ t =>
      (X i).definedOver_mt id σ (.rat _) ((X i).T_mem_mt id t))
  exact incl ((mem_special (g := fun _ => g)).mpr (fun _ => he))

lemma Independent.mt_eq (h : Independent X) (i : ι) :
    (X i).mt id = ⊤ := by
  obtain ⟨F⟩ := h.frame
  apply top_unique
  intro g _
  let t : HT := (g.det,1)
  let a := (X i).T (F.u t)
  have eq : a.val.det = g.val.det := by
    unfold a
    rw [F.spec, Units.val_mul, Units.val_mul, det_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, one_mul]
    simp [diag,t]
  rw [← mul_inv_cancel_left a g]
  exact mul_mem ((X i).T_mem_mt id _) (h.sl_mem i _ (by
    rw [Units.val_mul, det_mul, ← eq, ← det_mul, Units.inv_mul, det_one]))

public theorem Theory.assemblyStep : Theory where
  mt_eq := Independent.mt_eq
  generic {ι} _ {X} h _ hp hx F hF Q hQ := by
    let P := fun i => (X i).P
    rw [← mul_inv_cancel_left P Q]
    refine transfer hp hx hF (fun k =>
      closure_minimal subset_zClosure zClosed_zClosure.isClosed_euclidean
        (h.special_le_deep k (mem_special.mpr (fun i => ?_))))
    rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, det_mul, hQ,
      ← det_mul, Units.inv_mul, det_one]

end OAI.NumberTheory.Transcendence.MixedTate.Plane
