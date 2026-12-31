module

public import OAI.NumberTheory.Langlands.MGL.Concrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Fit
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.FractionalIdealOfIdele
import OAI.NumberTheory.Langlands.Place.Approximation

import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Representatives integral outside a fixed finite set of primes

Given finitely many primes, there is a finite set disjoint from those primes
such that every marking has a representative integral everywhere outside that set.
-/

open Filter Set Topology NumberField
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.MGL

open LatticeModifications

variable {F : Type} [Field F] [NumberField F]

lemma adjust (S : Finset Nat.Primes) (x : Idele F) :
    ∃ a : Fˣ, ∀ v : FinPlace F, v.p ∈ S →
      (Idele.principal F a * x) v.toPlace ∈ v.toPlace.ringUnits := by
  let s := (FinPlace.p : FinPlace F → _) ⁻¹' (S : Set Nat.Primes)
  let : Finite s := S.finite_toSet.preimage' (fun p _ => FinPlace.finite_over F p)
  by_cases e : s.Nonempty
  swap
  · exact ⟨1,fun v hv => (e ⟨v,hv⟩).elim⟩
  let V (i : s) := i.val.toPlace
  let P (i : s) := {u : (V i).Compˣ | u * x (V i) ∈ (V i).ringUnits}
  have op (i) : IsOpen (P i) :=
    (V i).isOpen_ringUnits.preimage (continuous_id.mul continuous_const)
  let O i := (fun y : (i : s) → (V i).Comp => y i) ⁻¹' (Units.val '' P i)
  have oo : IsOpen (⋂ i, O i) := isOpen_iInter_of_finite fun i =>
    (Units.isOpenEmbedding_val.isOpenMap _ (op i)).preimage (continuous_apply i)
  obtain ⟨a,ha⟩ := (Place.denseRange_pi V (fun _ _ h => Subtype.ext (Place.finite.inj h))).exists_mem_open oo
    ⟨fun i => (x (V i))⁻¹.val, mem_iInter.mpr fun i => ⟨_,show (x (V i))⁻¹ * x (V i) ∈ (V i).ringUnits by
      rw [inv_mul_cancel]; exact one_mem _, rfl⟩⟩
  have hn : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    obtain ⟨w,_,eq⟩ := mem_iInter.mp ha (⟨_,e.choose_spec⟩ : s)
    exact w.ne_zero eq
  refine ⟨Units.mk0 a hn,fun v hv => ?_⟩
  obtain ⟨w,hw,eq⟩ := mem_iInter.mp ha (⟨v,hv⟩ : s)
  have : w = Idele.principal F (Units.mk0 a hn) v.toPlace := Units.ext eq
  subst w
  exact hw

variable (F)

lemma finite_bad (S : Finset Nat.Primes) :
    ∃ T : Finset Nat.Primes, Disjoint S T ∧ ∀ x : Idele F, ∃ a : Fˣ,
      ∀ v : FinPlace F, v.p ∉ T → (Idele.principal F a * x) v.toPlace ∈ v.toPlace.ringUnits := by
  let c := fun x => IdeleClass.idealClass F (IdeleClass.mk F x)
  have f j : ∃ x, c x = j ∧
      ∀ v : FinPlace F, v.p ∈ S → x v.toPlace ∈ v.toPlace.ringUnits := by
    obtain ⟨x,hx⟩ := ((IdeleClass.idealClass_surjective F).comp (IdeleClass.mk_surjective F)) j
    obtain ⟨a,h⟩ := adjust S x
    exact ⟨_, by unfold c; rw [map_mul, IdeleClass.mk_principal, one_mul]; exact hx,h⟩
  choose x cx sx using f
  have bad : {v : FinPlace F | ¬∀ j, x j v.toPlace ∈ v.toPlace.ringUnits}.Finite :=
    eventually_cofinite.mp (eventually_all.mpr fun j =>
      Place.eventually_iff_finite.mp ((Idele.equiv F) (x j)).eventually)
  refine ⟨(bad.image FinPlace.p).toFinset,Finset.disjoint_left.mpr ?_,?_⟩
  · intro p hp h
    obtain ⟨v,hv,rfl⟩ := (Finite.mem_toFinset _).mp h
    exact hv (fun j => sx j v hp)
  intro y
  have h : IdeleClass.mk F (y / x (c y)) ∈ IdeleClass.level ∅ := by
    rw [← IdeleClass.idealClass_eq_one,map_div,map_div]
    exact div_eq_one.mpr (cx _).symm
  obtain ⟨z,hz,eq⟩ := IdeleClass.mem_level.mp h
  have hz' : IdeleClass.mk F (z * x (c y) / y) = 1 := by rw [map_div,map_mul,eq,map_div]; simp
  obtain ⟨a,ha⟩ := (IdeleClass.mk_eq_one _).mp hz'
  refine ⟨a,fun v hv => ?_⟩
  rw [ha,div_mul_cancel]
  have good : ∀ j, x j v.toPlace ∈ v.toPlace.ringUnits := by
    by_contra g
    exact hv ((Finite.mem_toFinset _).mpr ⟨_,g,rfl⟩)
  exact mul_mem (hz v.toPlace (notMem_empty _)) (good _)

variable {F} {n : ℕ}

lemma rat_diag (v : Place F) (a : Fin n → Fˣ) :
    eval v (rat (diag a)) = diag (fun i => Idele.principal F (a i) v) := by
  ext i j
  by_cases e : i = j <;> simp [e]

lemma adjust_diag {T : Finset Nat.Primes}
    (ok : ∀ x : Idele F, ∃ a : Fˣ, ∀ v : FinPlace F, v.p ∉ T →
      (Idele.principal F a * x) v.toPlace ∈ v.toPlace.ringUnits)
    {h : MGL n (Adele F)} (dh : ∀ v : FinPlace F, eval v.toPlace h ∈ diag.range) :
    ∃ γ : MGL n F, ∀ v : FinPlace F, v.p ∉ T → eval v.toPlace (rat γ * h) ∈ maxK n v.Comp := by
  choose x hx using dh
  let f (i : Fin n) : (v : Place F) → v.Compˣ
    | .finite v => x v i
    | .infinite _ => 1
  have ev i : ∀ᶠ v in cofinite, f i v ∈ v.ringUnits := by
    rw [Place.eventually_iff_finite]
    filter_upwards [Place.eventually_iff_finite.mp (eventually_maxK h)] with v hv
    rw [← hx v, diag_mem_maxK] at hv
    exact (v.mem_ringUnits _).mpr (hv i)
  let z i := (Idele.equiv F).symm ⟨f i,ev i⟩
  choose a ha using fun i => ok (z i)
  refine ⟨diag a,fun v hv => ?_⟩
  rw [map_mul,rat_diag, ← hx v, ← map_mul, diag_mem_maxK]
  intro i
  apply (v.mem_ringUnits _).mp
  exact ha i v hv

variable (F)

/-- Marking representatives simultaneously integral outside a fixed finite set. -/
public theorem auto_integral_outside
    [Tori.Fit]
    (S : Finset Nat.Primes) :
    ∃ T : Finset Nat.Primes, Disjoint S T ∧ ∀ {n : ℕ} (d : AutoSpace n F),
      ∃ h, toAuto h = d ∧ ∀ p ∉ T, primePart p h ∈ AtPrime.maxK n F p := by
  obtain ⟨T,d,ok⟩ := finite_bad F S
  refine ⟨T,d,?_⟩
  intro n x
  obtain ⟨g,rfl⟩ := toAuto_surjective x
  let O := {k | ∀ v, eval v (k⁻¹ * g) ∈ stageK n v}
  have oo : IsOpen O :=
    (isOpen_box (isOpen_stageK n) ((eventually_stageK n).mono fun _ h => congrArg _ h)).preimage
      (continuous_inv.mul continuous_const)
  have ne : O.Nonempty := ⟨g,fun v => by rw [inv_mul_cancel,map_one]; exact one_mem _⟩
  let I : Set (Place F) := Set.range NumberField.InfinitePlace.toPlace
  have fit := Tori.Fit.dense (n := n) I (range_nonempty _)
  obtain ⟨_,⟨_,⟨γ,rfl⟩,h,hh,rfl⟩,k⟩ := fit.exists_mem_open oo ne
  obtain ⟨a,ha⟩ := adjust_diag ok (h := h)
    (fun v => hh v.toPlace (by rintro ⟨_,e⟩; cases e))
  refine ⟨rat (a * γ⁻¹) * g, toAuto_rat_mul .., ?_⟩
  rw [show rat (a * γ⁻¹) * g = rat a * h * ((rat γ * h)⁻¹ * g) by
    rw [map_mul,map_inv]; group]
  intro p hp v _
  change eval v.val.toPlace (_ * _) ∈ maxK n _
  rw [map_mul]
  exact mul_mem (ha v.val (v.property.symm ▸ hp)) (k v.val.toPlace)

end OAI.NumberTheory.Langlands.MGL
