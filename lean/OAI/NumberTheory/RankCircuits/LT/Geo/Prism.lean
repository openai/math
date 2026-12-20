module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Reed
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

open Polynomial

/-- Semilocal property for the coefficient rings we need. -/
def Prism (R : Type) [CommRing R] : Prop :=
  ∃ (K ι : Type) (_ : Field K) (_ : CharZero K) (_ : Finite ι) (f : ι → R →+* K),
    ∀ x, (∀ i, f i x ≠ 0) → IsUnit x

namespace Prism

theorem of_field (F : Type) [Field F] [CharZero F] : Prism F :=
  ⟨F,Unit,inferInstance,inferInstance,inferInstance,
    fun _ => RingHom.id _, fun _ h => isUnit_iff_ne_zero.mpr (h ())⟩

theorem unitNat (r : Prism R) {n : ℕ} (hn : 0 < n) : IsUnit (n : R) := by
  obtain ⟨K,ι,_,_,_,f,h⟩ := r
  exact h _ (fun i => by simpa using hn.ne')

open Filter

theorem sample (r : Prism R) (p : R[X])
    (h : ∀ (K : Type) [Field K] [CharZero K] (f : R →+* K),
      (∀ x, f (p.eval x) = 0) → False) :
    ∃ n : ℕ, IsUnit (p.eval (n : R)) := by
  obtain ⟨K,ι,_,_,_,f,u⟩ := r
  have ev : ∀ᶠ n : ℕ in cofinite, ∀ i, f i (p.eval (n : R)) ≠ 0 := by
    rw [eventually_all]
    intro i
    have fin : {x | (p.map (f i)).IsRoot x}.Finite := by
      by_contra hi
      have eq := eq_zero_of_infinite_isRoot _ hi
      exact h K (f i) fun x => by rw [← eval_map_apply, eq, eval_zero]
    have e : ∀ᶠ n : ℕ in cofinite, ¬ (p.map (f i)).IsRoot n :=
      (fin.preimage (Nat.cast_injective (R := K)).injOn).compl_mem_cofinite
    filter_upwards [e] with n hn
    rwa [← eval_map_apply,map_natCast]
  obtain ⟨n,hn⟩ := ev.exists
  exact ⟨n,u _ hn⟩

theorem cyclic (r : Prism R) (p : Reed R) (y : GL2 R)
    (hy : traceDet y = traceDet p.mat) :
    ∃ g, g⁻¹ * y * g = p.mat := by
  rw [p.traceDet_mat,traceDet,GL2.val_det,Prod.mk.injEq] at hy
  have et : p.b = y.a + y.d := hy.1.symm
  have ea : p.a = -(y.a*y.d - y.b*y.c) := by rw [hy.2, neg_neg]
  let P := C y.c + C y.d * X - (C y.a + C y.b * X) * X
  have sampleP : ∃ n : ℕ, IsUnit (P.eval (n : R)) := by
    apply r.sample
    intro K _ _ f van
    have hc : f y.c = 0 := by simpa [P] using van 0
    have h1 := van 1
    have h2 := van (-1)
    simp [P,hc] at h1 h2
    have hd : f y.d = f y.a := mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (by
      linear_combination h1 - h2)
    apply (p.sep.map f).ne_zero
    rw [et,ea]
    simp only [map_add,map_mul,map_sub,map_neg,map_ofNat,map_pow,hc,hd]
    ring
  obtain ⟨n,hn⟩ := sampleP
  let g : GL2 R := ⟨1,y.a + y.b*n,n,y.c + y.d*n, by simpa [P] using hn⟩
  use g
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  ext <;> simp [g, Reed.mat, et,ea] <;> ring

end Prism

end OAI.NumberTheory.RankCircuits.LT.Geo
