module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionEuler
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionPartial

/-!
# Differentiating Euler identities vertically
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

open scoped LaurentSeries
namespace Relation

variable {f : Series} {k : ℕ} (P : Relation f k)

def response : LField :=
  -(embed (P.gradient .anomaly)) / embed (P.gradient .target)

theorem variation (hmin : P.Minimal) (r : ℕ+) (b : ℚ) :
    ∀ᶠ n : ℕ in atTop, ∀ D, Vertical n.factorial D →
      (r : ℂ) • D (shift r b (embed f)) = shift r b P.response := by
  filter_upwards [vertical_shift r b] with n hn D hD
  obtain ⟨a,d,z⟩ := hn D hD
  let σ := (shift r b).comp embed
  have e := P.differential D (σ qe) (σ qa) (σ qd) (σ f) a d
  rw [← P.map_eval, ← P.map_par, ← P.map_par,
    show P.eval qe qa qd f = 0 from P.van, map_zero, map_zero] at e
  have v : (0:LField) = (r : ℂ) • _ := (smul_zero _).symm.trans (congrArg _ e)
  change (r : ℂ) • D (σ qe) = 1 at z
  have swap (x y : LField) : (r:ℂ) • (x*y) = x * ((r:ℂ) • y) := by
    rw [Algebra.smul_def (r:ℂ) y, Algebra.smul_def (r:ℂ) (x*y), mul_left_comm]
  rw [smul_add, swap, z, mul_one, swap] at v
  rw [response, map_div₀, map_neg]
  have inj : Function.Injective σ := (shift r b).injective.comp embed_injective
  have h : σ (P.gradient .target) ≠ 0 :=
    (map_ne_zero_iff σ inj).mpr (P.gradient_ne hmin P.has_target)
  refine (eq_div_iff h).mpr ?_
  rw [mul_comm, eq_neg_iff_add_eq_zero, add_comm]
  exact v.symm

theorem euler_response (hmin : P.Minimal) (r : ℕ+) (t : ℂ)
    (h : Euler r (t*r) ((r:ℂ)*r) (embed f)) :
    Euler r t 1 P.response := by
  obtain ⟨n,a,d,b⟩ := ((P.variation hmin r 0).and ((P.variation hmin (r*r) 0).and
    (eventually_all.mpr fun i : Fin r => P.variation hmin 1 (i.val/(r:ℚ))))).exists
  have : NeZero n.factorial := ⟨n.factorial_pos.ne'⟩
  obtain ⟨D,hD⟩ := exists_vertical n.factorial
  rw [Euler] at h ⊢
  rw [one_smul, ← a D hD, ← d D hD]
  have e := congrArg D h
  rw [D.map_smul, map_add, D.map_smul, map_sum] at e
  rw [← mul_smul, e, PNat.mul_coe, Nat.cast_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simpa using b i D hD

end Relation

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
