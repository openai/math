module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Rep
import OAI.NumberTheory.Transcendence.Modularity.Seed.Kernel

/-!
# Trace two gives inertia-fixed torsion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Module

section
variable {R : Type} [CommRing R] {G : Type} [Group G]

private lemma matrix_aux (ρ : G →* Matrix (Fin 2) (Fin 2) R)
    (ht : ∀ g, Matrix.trace (ρ g) = 2) (g h : G) :
    (ρ g - 1) * (ρ h - 1) = - ((ρ h - 1) * (ρ g - 1)) := by
  rw [eq_neg_iff_add_eq_zero, Seed.polar_two]
  simp [sub_mul, mul_sub, ← map_mul, ht]

variable {V : Type} [AddCommGroup V] [Module R V]
    (b : Basis (Fin 2) R V)
include b

private lemma anti (ρ : G →* Module.End R V)
    (ht : ∀ g, LinearMap.trace R V (ρ g) = 2) (g h : G) :
    (ρ g - 1) * (ρ h - 1) = - ((ρ h - 1) * (ρ g - 1)) := by
  let f := LinearMap.toMatrixAlgEquiv b
  apply f.injective
  rw [map_neg, map_mul, map_mul, map_sub, map_sub, map_one]
  exact matrix_aux (f.toMonoidHom.comp ρ)
    (fun g => (LinearMap.trace_eq_matrix_trace _ b _).symm.trans (ht g)) _ _

lemma exists_fixed_of_trace_two [IsDomain R] [CharZero R]
    (ρ : G →* Module.End R V) (ht : ∀ g, LinearMap.trace R V (ρ g) = 2) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  let N (g) := ρ g - 1
  have ac (g h) : N g * N h = - (N h * N g) := anti b ρ ht g h
  have ac' (f g h) : N f * (N g * N h) = - ((N g * N h) * N f) := by
    rw [show N g * N h = N (g*h) - N g - N h by simp [N]; noncomm_ring]
    conv_rhs => rw [sub_mul, sub_mul]
    rw [mul_sub, mul_sub, ac, ac f g, ac f h]; abel
  by_contra! hc
  have kill (v : V) (hv : ∀ g, N g v = 0) : v = 0 := by
    by_contra hne
    obtain ⟨g,hg⟩ := hc v hne
    exact hg (sub_eq_zero.mp (hv g))
  have : Module.Free R V := Module.Free.of_basis b
  refine b.ne_zero 0 (kill _ (fun h => kill _ (fun g => kill _ (fun f => ?_))))
  refine (smul_eq_zero.mp ?_).resolve_left (two_ne_zero (α := R))
  rw [two_smul, ← End.mul_apply, ← End.mul_apply]
  conv_lhs =>
    lhs
    rw [mul_assoc, ac']
  conv_lhs =>
    rhs
    rw [ac f g, neg_mul, mul_assoc, ac f h, mul_neg, neg_neg, ← mul_assoc]
  rw [LinearMap.neg_apply, neg_add_cancel]

end

open Arith Arith.Local

variable {q : Nat.Primes}

/-- Unipotent inertia gives unramified points of exact prime-power order. -/
lemma exists_point_of_inertia_trace (E : EC ℚ_[q]) (p : Nat.Primes)
    (b : Basis (Fin 2) ℤ_[p] ((E.map (algebraMap _ (Qpbar q))).Tate p))
    (ht : ∀ g ∈ inertia q, E.trTate p g = 2) (n : ℕ) :
    ∃ P : (E.map (algebraMap _ (Qpbar q))).Pt, addOrderOf P = p.val ^ (n+1) ∧
      ∀ g ∈ inertia q, P.mapTo g.toRingHom (map_map_gal _ g) = P := by
  classical
  obtain ⟨x,hx,h⟩ := exists_fixed_of_trace_two b
    ((E.galTate p).comp (inertia q).subtype) (fun g => ht g.1 g.2)
  have ex : ∃ m, x.ev m ≠ 0 :=
    not_forall.mp (fun e => hx (TateModule.ext e))
  generalize hm : Nat.find ex = m
  have hn : x.ev m ≠ 0 := hm ▸ Nat.find_spec ex
  refine ⟨x.ev (m+n), addOrderOf_eq_prime_pow (by rw [x.step_iter]; exact hn) ?_,
    fun g hg => congrArg (fun y => y.ev (m+n)) (h ⟨g,hg⟩)⟩
  cases m with
  | zero => simp at hn
  | succ m =>
    rw [show m+1+n=m+(n+1) by omega, x.step_iter]
    exact not_not.mp (Nat.find_min ex (by omega : m < Nat.find ex))

end OAI.NumberTheory.Transcendence.Modularity.EC
