module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Envelope
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.Algebra.Module.Submodule.Union

/-!
# A separating element on finitely many fibers

Avoid the finitely many primes of the tensor square over these points
where some coordinate separates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

namespace Envelope
open Algebra.TensorProduct
open scoped TensorProduct

variable {k : Type} [Field k] [Infinite k]
variable {A C : Type} [CommRing A] [CommRing C]
variable {s : Set (PrimeSpectrum A)}

/-- Image prime. -/
def kernel {Ω : Type} [CommRing Ω] [IsDomain Ω] (f : A →+* Ω) : PrimeSpectrum A :=
  ⟨RingHom.ker f, RingHom.ker_isPrime _⟩

lemma kernel_comp {Ω : Type} [CommRing Ω] [IsDomain Ω] (f : C →+* Ω) (g : A →+* C) :
    kernel (f.comp g) = PrimeSpectrum.comap g (kernel f) := rfl

def Separates (g : A →+* C) (s : Set (PrimeSpectrum A)) (h : C) : Prop :=
  ∀ {Ω : Type} [Field Ω] (u v : C →+* Ω),
    kernel (u.comp g) ∈ s → u.comp g = v.comp g → u h = v h → u = v

lemma separate [Algebra k A] [Algebra k C] [Algebra A C] [IsScalarTower k A C]
    [Module.Finite A C] (x : C →ₐ[k] k) (hs : s.Finite) :
    ∃ h : C, x h = 0 ∧ Separates (algebraMap A C) s h := by
  let T := C ⊗[A] C
  let t := PrimeSpectrum.comap (algebraMap A T) ⁻¹' s
  have : Finite t := (Algebra.QuasiFinite.finite_comap_preimage hs).to_subtype
  let l : C →ₐ[A] T := includeLeft
  let r : C →ₐ[A] T := includeRight
  let N (p : PrimeSpectrum T) : Submodule k C :=
    ((p.asIdeal.restrictScalars A).comap (l.toLinearMap - r.toLinearMap)).restrictScalars k
  obtain ⟨h, avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun p : {p : t // N p ≠ ⊤} => N p.val) (fun p => p.property)
  refine ⟨h - algebraMap k C (x h), by rw [map_sub, x.commutes]; exact sub_self _, ?_⟩
  intro Ω _ u v mem eq e
  rw [map_sub, map_sub, IsScalarTower.algebraMap_apply k A C] at e
  have eh : u h = v h := sub_left_inj.mp (e.trans (by
    rw [show v _ = u (algebraMap A C _) from RingHom.congr_fun eq.symm _]))
  let := (u.comp (algebraMap A C)).toAlgebra
  let u' : C →ₐ[A] Ω := { u with commutes' := fun _ => rfl }
  let v' : C →ₐ[A] Ω := { v with commutes' := RingHom.congr_fun eq.symm }
  let f : T →ₐ[A] Ω := lift u' v' (fun _ _ => Commute.all _ _)
  let p := kernel f.toRingHom
  have mem' : p ∈ t := by
    change PrimeSpectrum.comap _ (kernel _) ∈ s
    rw [← kernel_comp, show f.toRingHom.comp _ = u.comp (algebraMap A C) from
      RingHom.ext f.commutes]
    exact mem
  have crit (c : C) : c ∈ N p ↔ u c = v c := by
    have L : f (l c) = u c := DFunLike.congr_fun
      (lift_comp_includeLeft u' v' (fun _ _ => Commute.all _ _)) c
    have R : f (r c) = v c := DFunLike.congr_fun
      (lift_comp_includeRight u' v' (fun _ _ => Commute.all _ _)) c
    change f (l c - r c) = 0 ↔ _
    rw [map_sub, L, R, sub_eq_zero]
  have full : N p = ⊤ := by
    by_contra ne
    exact avoid ⟨⟨p, mem'⟩, ne⟩ ((crit _).mpr eh)
  exact RingHom.ext fun c => (crit c).mp (by rw [full]; trivial)

end Envelope
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
