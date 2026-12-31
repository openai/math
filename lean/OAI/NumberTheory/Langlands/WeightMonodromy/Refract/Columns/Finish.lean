module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Statement
public import OAI.NumberTheory.Langlands.MonodromyAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Split
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Twist
import OAI.NumberTheory.Langlands.FRep.PeriodBasic

/-!
# Passing to the classical ring. Positivity.

This file is part of the closure layer. We leave the import of the
p-adic monodromy proof to Closure.lean.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

open Module
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]

variable {i : G →* Gp p} (Y : FRep E G)

local notation "k" => ℚ_[p]

open Period.Classic Filter
open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical

local notation "R" => E ⊗[k] C p
local notation "inc" => Algebra.TensorProduct.map (AlgHom.id E E) (C.compare p)
local notation "pos" => AlgHom.range
  (Algebra.TensorProduct.map (AlgHom.id E E) (C.ofPlus p))

private lemma clearPos (z : R) :
    ∀ᶠ m : ℕ in atTop, ((1 : E) ⊗ₜ[k] (C.u p ^ m)) * z ∈ pos := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h h' =>
    filter_upwards [h, h'] with m hm hm'
    rw [mul_add]
    exact Subalgebra.add_mem _ hm hm'
  | tmul a b =>
    obtain ⟨n, y, hy⟩ := C.clears b
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    refine ⟨a ⊗ₜ[k] (tplus p ^ (m - n) * y), ?_⟩
    change a ⊗ₜ[k] C.ofPlus p _ = _
    rw [map_mul, map_pow, C.u_eq, hy, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

private lemma arrange {r : ℕ} (hi : IsOpen (Set.range i)) (b : Basis (Fin r) E Y.dual) :
    ∃ M, ∀ m : ℕ, M ≤ m → ∀ x j, entries i (twist i Y m) b x j ∈ pos := by
  have := Y.dual.finiteDCris hi
  let c := finBasis E (Y.dual.DCris i)
  have h : ∀ᶠ m : ℕ in atTop, ∀ a j,
      ((1 : E) ⊗ₜ[k] (C.u p ^ m)) * entries i Y b (c a) j ∈ pos :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => clearPos _
  refine eventually_atTop.mp ?_
  filter_upwards [h] with m hm x j
  obtain ⟨y, e⟩ := from_twist Y m x
  change inc (PT.coords b x.val j) ∈ pos
  rw [← e, PT.coords_rmul, map_mul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_pow]
  change ((1 : E) ⊗ₜ[k] (C.u p ^ m)) * entries i Y b y j ∈ pos
  rw [← c.sum_repr y, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [map_smul, Pi.smul_apply, mul_smul_comm]
  exact Subalgebra.smul_mem _ (hm _ _) _

private lemma complete [PeriodMonodromy] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [FiniteDimensional k E]
    (hi : IsOpenMap i) (hc : Continuous i) (hy : Y.DRAdmissible i) : Laws i Y := by
  have h := hi.isOpen_range
  have st := hy.potSt h hc
  exact {
    finite := by have := fixedUnram.finite h; infer_instance
    factors := factors h
    small := fun _ => by have := Y.dual.finiteDCris h; infer_instance
    powers := powers h Y
    coker := fun σ => bridge Y σ hi st ((hy.dual h).potSt h hc)
    split := by
      intro σ n hn r b s a ha
      obtain ⟨L, hL⟩ := split b hi st hn ha
      have hh := congrArg (·.map inc) hL
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero inc) (map_one inc)] at hh
      exact ⟨L.map inc, hh⟩
    twists := twists Y h hy
    positivity := arrange Y h
  }

public theorem modulo_monodromy [PeriodMonodromy] : Results := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hi hc Y
  exact ⟨complete Y hi hc, fun e => FRep.dRAdmissible_map_iff e⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns
