module

public import OAI.NumberTheory.Transcendence.Modularity.Tester
import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
import OAI.NumberTheory.Transcendence.Modularity.Compact
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Algebra.Group.Pi.Units

/-!
# Local properties of tester algebras

For a finite family of continuous representations this is finite as module;
for representations with the same reduction, it's local with the expected residue field.
-/

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local IsLocalRing Matrix

variable {p : Nat.Primes} {I : Type*}

namespace tester

variable (O : Type*) [CommRing O] [Algebra O (OBar p)]
    (r : I → GR GQ (OBar p))

section

variable {r} [Finite I]

private theorem finite_zp (hc : ∀ i, Continuous (r i)) :
    Module.Finite ℤ_[p] (tester ℤ_[p] r) := by
  let f i : GQ →* Matrix (Fin 2) (Fin 2) (Qpbar p) :=
    (algebraMap (OBar p) (Qpbar p)).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp (r i))
  have hf i : Continuous (f i) :=
    (Units.continuous_val.comp (hc i)).matrix_map continuous_subtype_val
  choose K hfd he using fun i => finite_field_matrix (f i) (hf i)
  let A i := (IsScalarTower.toAlgHom ℤ_[p] (integers (K i)) (OBar p)).range
  have ha i g m n : (r i g).val m n ∈ A i :=
    ⟨⟨⟨_, he i g m n⟩, show ‖f i g m n‖ ≤ 1 from ((r i g).val m n).prop⟩, rfl⟩
  have h i (x : tester ℤ_[p] r) : eval _ r i x ∈ A i := by
    induction x using induction with
    | base a => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
    | tr g => rw [eval_tr, GR.tr, trace_fin_two]; exact add_mem (ha ..) (ha ..)
    | det g =>
        change (r i g).val.det ∈ A i
        rw [det_fin_two]
        exact sub_mem (mul_mem (ha ..) (ha ..)) (mul_mem (ha ..) (ha ..))
    | add _ _ h k => rw [map_add]; exact add_mem h k
    | mul _ _ h k => rw [map_mul]; exact mul_mem h k
  have hfin i : Module.Finite ℤ_[p] (A i) :=
    Module.Finite.range (IsScalarTower.toAlgHom ℤ_[p] (integers (K i)) (OBar p)).toLinearMap
  refine Module.Finite.of_injective (LinearMap.pi fun i =>
    ((eval _ r i).codRestrict (A i) (h i)).toLinearMap) (fun x y heq => ?_)
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun heq i))

variable [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O (OBar p)]

public theorem finite (hc : ∀ i, Continuous (r i)) :
    Module.Finite O (tester O r) := by
  have := finite_zp hc
  constructor
  rw [← span_extend ℤ_[p] r O]
  exact (Module.Finite.iff_fg.mp (Module.Finite.range (extend ℤ_[p] r O).toLinearMap)).span

public theorem compactSpace [TopologicalSpace O] [CompactSpace O]
    [ContinuousSMul O (OBar p)] (hc : ∀ i, Continuous (r i)) :
    CompactSpace (tester O r) :=
  haveI := finite O hc
  Module.Finite.compactSpace O _

end

public theorem continuous_eval (i : I) : Continuous (eval O r i) :=
  (continuous_apply i).comp continuous_subtype_val

public theorem continuous_tr (hc : ∀ i, Continuous (r i)) :
    Continuous (tr O r) :=
  (continuous_pi fun i => GR.continuous_tr (hc i)).subtype_mk _

public theorem continuous_det (hc : ∀ i, Continuous (r i)) :
    Continuous (det O r) :=
  (continuous_pi fun i => Units.continuous_val.comp <| GR.continuous_det (hc i)).subtype_mk _

variable {r}
variable {ρ : Res p} (hr : ∀ i, (r i).reduceBar = ρ.toBar)
include hr

public theorem residue_tr (i : I) (g : GQ) :
    residue (OBar p) ((r i).tr g) = algebraMap _ _ (ρ.tr g) := by
  simpa only [GR.reduceBar, Res.toBar, GR.tr_map] using congrArg (·.tr g) (hr i)

public theorem residue_det (i : I) (g : GQ) :
    residue (OBar p) ((r i).det g) = algebraMap _ _ ((ρ.det g : ZMod p)) := by
  simpa [GR.reduceBar, Res.toBar] using congrArg (fun v => (v.det g).val) (hr i)

public theorem residue_gap (i : I) (q : Nat.Primes) :
    residue (OBar p) ((r i).gap q) = algebraMap _ _ (ρ.gap q) := by
  simpa only [GR.reduceBar, Res.toBar, GR.gap_map] using congrArg (·.gap q) (hr i)

public theorem exists_residue (x : tester O r) :
    ∃ a : O, ∀ i, residue (OBar p) (eval O r i x) =
      residue (OBar p) (algebraMap _ _ a) := by
  induction x using induction with
  | base a =>
      exact ⟨_, fun i => congrArg _ (AlgHom.commutes _ a)⟩
  | tr g =>
      exact ⟨(ρ.tr g).val, fun i => by
        rw [eval_tr, residue_tr hr, map_natCast, map_natCast,
          ← map_natCast (algebraMap (ZMod p) (kBar p)), ZMod.natCast_zmod_val]⟩
  | det g =>
      exact ⟨(ρ.det g).val.val, fun i => by
        rw [eval_det, residue_det hr, map_natCast, map_natCast,
          ← map_natCast (algebraMap (ZMod p) (kBar p)), ZMod.natCast_zmod_val]⟩
  | add _ _ h k =>
      obtain ⟨a,ha⟩ := h
      obtain ⟨b,hb⟩ := k
      exact ⟨a+b, fun i => by simp only [map_add, ha, hb]⟩
  | mul _ _ h k =>
      obtain ⟨a,ha⟩ := h
      obtain ⟨b,hb⟩ := k
      exact ⟨a*b, fun i => by simp only [map_mul, ha, hb]⟩

omit hr in
public theorem isLocalHom [Nonempty I] [IsLocalHom (algebraMap O (OBar p))] :
    IsLocalHom (algebraMap O (tester O r)) := by
  refine ⟨fun x h => (isUnit_map_iff (algebraMap O (OBar p)) x).mp ?_⟩
  exact h.map (eval O r Classical.ofNonempty)

variable [Finite I] [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O (OBar p)]

omit hr [Algebra ℤ_[p] O] [Algebra O (OBar p)] [IsScalarTower ℤ_[p] O (OBar p)] in
private theorem aux {B : Type*} [CommRing B] [Algebra O B] [Algebra.IsIntegral O B]
    (A : Subalgebra O B) (x : A) (h : IsUnit (x : B)) : IsUnit x :=
  haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.tower_top O
  haveI := Algebra.IsIntegral.isLocalHom A B
  (isUnit_map_iff (algebraMap A B) x).mp h

public theorem isLocalHom_eval (i : I) : IsLocalHom (eval O r i) := by
  have : Algebra.IsIntegral ℤ_[p] (I → OBar p) := Algebra.IsIntegral.trans (OBar p)
  have : Algebra.IsIntegral O (I → OBar p) := Algebra.IsIntegral.tower_top ℤ_[p]
  refine ⟨fun x h => aux O _ x ?_⟩
  obtain ⟨a,ha⟩ := exists_residue O hr x
  refine Pi.isUnit_iff.mpr fun j => ?_
  change IsUnit (eval O r j x)
  rwa [← residue_ne_zero_iff_isUnit, ha, ← ha i, residue_ne_zero_iff_isUnit]

public theorem isLocalHom_eval' (i : I) : IsLocalHom (eval O r i).toRingHom :=
  haveI := isLocalHom_eval O hr i
  ⟨IsLocalHom.map_nonunit (f := eval O r i)⟩

variable [Nonempty I]

public theorem isLocalRing : IsLocalRing (tester O r) :=
  haveI := isLocalHom_eval' O hr Classical.ofNonempty
  (eval O r Classical.ofNonempty).toRingHom.domain_isLocalRing

variable [IsLocalRing (tester O r)]

public theorem strict :
    Function.Surjective (algebraMap O (ResidueField (tester O r))) := by
  let i : I := Classical.ofNonempty
  have := isLocalHom_eval' O hr i
  intro x
  obtain ⟨x,rfl⟩ := residue_surjective x
  obtain ⟨a,h⟩ := exists_residue O hr x
  refine ⟨a, ?_⟩
  change residue _ (algebraMap O (tester O r) a) = _
  apply (ResidueField.map (eval O r i).toRingHom).injective
  simpa [ResidueField.map_residue] using (h i).symm

public theorem residue_surj [IsLocalRing O] [IsLocalHom (algebraMap O (tester O r))] :
    Function.Surjective (algebraMap (ResidueField O) (ResidueField (tester O r))) := by
  intro x
  obtain ⟨a,rfl⟩ := strict O hr x
  exact ⟨residue O a, ResidueField.algebraMap_residue _⟩

public theorem gap_mem_maximalIdeal_iff (q : Nat.Primes) :
    gap O r q ∈ maximalIdeal (tester O r) ↔ ρ.gap q = 0 := by
  let i : I := Classical.ofNonempty
  have := isLocalHom_eval' O hr i
  rw [← residue_eq_zero_iff,
      ← map_eq_zero (ResidueField.map (eval O r i).toRingHom),
      ResidueField.map_residue, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, eval_gap, residue_gap hr, map_eq_zero]

end tester

end OAI.NumberTheory.Transcendence.Modularity
