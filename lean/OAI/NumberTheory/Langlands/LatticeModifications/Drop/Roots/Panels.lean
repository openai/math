module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots.Glass
public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.LatStatement
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint
import OAI.NumberTheory.Langlands.AG.RedCore
import Mathlib.FieldTheory.PerfectClosure

/-!
# Polishing the roof
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots

open Langlands

open Langlands.AG Function
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}
variable {d : ℕ}
variable {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
open _root_.CategoryTheory Space Langlands.Witt Witness
local notation "CC" => CommAlgCat.of k
variable {X Y : Space k}
variable {A : CommAlgCat.{0} k}
variable {B : CommAlgCat.{0} k}
variable {C : CommAlgCat.{0} k}

variable (p) in
structure Polish (j : C ⟶ B) : Prop where
  power : ∀ b : B, ∃ n : ℕ, ∃ c, j c = b ^ (p ^ n)
  lift {K : Type} [Field K] [Algebra k K] [PerfectRing K p] (r : C ⟶ CC K) :
    ∃ φ, j ≫ φ = r

omit [PerfectRing k p] in
lemma polish (p : ℕ) [Fact p.Prime] [ZeroCast k p] (C : CommAlgCat.{0} k) :
    ∃ (B : CommAlgCat.{0} k) (_ : PerfectRing B p) (j : C ⟶ B), Polish p j := by
  cases subsingleton_or_nontrivial C
  · refine ⟨C, ⟨bijective_of_subsingleton _⟩, 𝟙 _, fun b => ⟨0,_,rfl⟩, fun r => ⟨_,Category.id_comp r⟩⟩
  -- cf. AG.PerfectionPoint
  have := ZeroCast.charP C p
  let t := PerfectClosure.of C p
  let := (t.comp (algebraMap k C)).toAlgebra
  let j : C ⟶ CC (PerfectClosure C p) :=
    CommAlgCat.ofHom ({ t with commutes' := fun _ ↦ rfl } : C →ₐ[k] PerfectClosure C p)
  refine ⟨_, inferInstanceAs (PerfectRing (PerfectClosure C p) p), j, ?_, ?_⟩
  · intro x
    obtain ⟨⟨n,a⟩, rfl⟩ := PerfectClosure.mk_surjective C p x
    exact ⟨n,a, by rw [← iterate_frobenius, PerfectClosure.iterate_frobenius_mk]; rfl⟩
  · intro K _ _ _ r
    have := ZeroCast.algebra k K p
    have := ZeroCast.charP K p
    let g := PerfectClosure.lift C p K r.hom.toRingHom
    refine ⟨CommAlgCat.ofHom ({g with commutes' := fun x => r.hom.commutes x} :
      PerfectClosure C p →ₐ[k] K), ?_⟩
    ext; rfl

omit [ZeroCast k p] [PerfectRing k p] in
lemma Polish.roof {j : C ⟶ B} (h : Polish p j) (i : A ⟶ C)
    (fi : i.hom.toRingHom.Finite) (inj : Injective (i ≫ j)) :
    letI := (i ≫ j).hom.toRingHom.toAlgebra
    Roof p A B := by
  classical
  let := i.hom.toRingHom.toAlgebra
  let := (i ≫ j).hom.toRingHom.toAlgebra
  let g : C →ₐ[A] B := {j.hom.toRingHom with commutes' := fun _ => rfl}
  have : Module.Finite A C := fi
  refine ⟨inj, ⟨fun b => ?_⟩, ?_⟩
  · obtain ⟨n,c,eq⟩ := h.power b
    exact IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n)
      (eq ▸ show IsIntegral A (j c) from IsIntegral.map g (Algebra.IsIntegral.isIntegral _))
  · obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := A) (A := C)
    refine ⟨s.image g, fun b => ?_⟩
    obtain ⟨n,c,e⟩ := h.power b
    refine ⟨n, ?_⟩
    rw [Finset.coe_image,Algebra.adjoin_image,hs]
    exact ⟨c,trivial,e⟩

open ProjSpace QC
local notation "I" => Index n d
local notation "P" => ProjSpace X I
local notation "O" => O1 X I
local notation "o" => (none : Index n d)
local notation "U" => ProjSpace.Chart X o
local notation "j₀" => chart X o
variable {F : Family p n d X Y} {s : Seed p n d k}
variable {S : Set (ProjSpace X (Index n d)).Pt}
variable {a : Spec A ⟶ X}

omit [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] in
lemma Over.polish {i : A ⟶ C} {v : U C} (h : Over p S a i v)
    {j : C ⟶ B} (hj : Polish p j) : Over p S a (i ≫ j) ((U).map j v) where
  base := by
    change X.map j v.1 = _
    erw [h.base, ← a.naturality]; rfl
  inPt φ := by rw [← Space.map_comp]; exact h.inPt _
  lift r x e hx := by
    obtain ⟨φ,rfl,rfl⟩ := h.lift r x e hx
    obtain ⟨ψ,rfl⟩ := hj.lift φ
    exact ⟨ψ,Category.assoc ..,(Space.map_comp ..).symm⟩

lemma high (F : Family p n d X Y) (a : Spec A ⟶ X) (q : Ideal A) (hq : q.IsPrime) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : ZeroCast K p) (_ : PerfectRing K p)
      (_ : IsAlgClosed K) (r : A ⟶ CC K) (y : Y (CC K)),
      F.f.app y = a.app r ∧ ∀ b, b ∈ q ↔ r b = 0 := by
  let t := (ptSpec A).symm ⟨q,hq⟩
  have z := pb.isPullback a F.f
  obtain ⟨w,ew⟩ := F.surj (ptMap a t)
  obtain ⟨u,eu,-⟩ := z.exists_pt _ _ ew.symm
  obtain ⟨K,_,_,hp,hP,hK,u,rfl⟩ := pointAlgPerfect p u
  refine ⟨K,_,_,hp,hP,hK,_,_, (z.w_app u).symm, fun b => ?_⟩
  rw [ptMap_point] at eu
  have ee := congrArg (ptSpec A) eu
  unfold t at ee
  rw [ptSpec_point, Homeomorph.apply_symm_apply] at ee
  change b ∈ (⟨q,hq⟩ : PrimeSpectrum A).asIdeal ↔ _
  rw [← ee]; rfl

lemma by_prime [PerfectRing A p] (F : Family p n d X Y) (a : Spec A ⟶ X) (x : A)
    (h : ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      [IsAlgClosed K] (r : A ⟶ CC K) (y : Y (CC K)),
      F.f.app y = a.app r → r x = 0) : x = 0 := by
  have := isReduced_of_pfrob_bij p A
  change x ∈ (0 : Ideal A)
  rw [← nilradical_eq_zero, nilradical_eq_sInf,Ideal.mem_sInf]
  intro q hq
  obtain ⟨K,_,_,_,_,_,r,y,e,ker⟩ := high F a q hq
  exact (ker x).mpr (h r y e)

variable {i : A ⟶ B} {v : ProjSpace.Chart X (none : Index n d) B}
variable (h : Over p S a i v) (hs : Screen F s S)
variable (ha : ∀ x, ptMap a x ∈ clearSky s S)
variable [Witness.API p]
include h hs ha
lemma Over.extend {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    [IsAlgClosed K] (r : A ⟶ CC K) (y : Y (CC K)) (e : F.f.app y = a.app r) :
    ∃ φ, i ≫ φ = r := by
  obtain ⟨x,ex,hx⟩ := clear_sol hs y (by erw [e,←ptMap_point]; exact ha _)
  obtain ⟨φ,eφ,-⟩ := h.lift r x (ex.trans e) hx
  exact ⟨φ,eφ⟩

variable [PerfectRing A p]
lemma Over.injective : Injective i := by
  intro x y eq
  apply sub_eq_zero.mp
  apply by_prime F a
  intro K _ _ _ _ _ r z e
  obtain ⟨φ,rfl⟩ := h.extend hs ha r z e
  change φ (i (x-y)) = _
  rw [map_sub,eq,sub_self,map_zero]

omit h in
lemma panels [RootProjective k] :
    ∃ (B : CommAlgCat.{0} k) (_ : PerfectRing B p) (i : A ⟶ B) (v : U B),
      Over p S a i v ∧ (letI := i.hom.toRingHom.toAlgebra; Roof p A B) := by
  obtain ⟨C,i,v,h,fin⟩ := over hs ha
  obtain ⟨B,hB,j,hj⟩ := polish p C
  exact ⟨B,hB,i ≫ j,_,h.polish hj,hj.roof i fin ((h.polish hj).injective hs ha)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots
