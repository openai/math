module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BD
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A residue map landing in the complex numbers

For making direct use of Hodge theory on a leading term. We identify
the residue field of BD with the complex numbers (not just embed them)
to allow an easy invocation of Nakayama.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Leading
open Arith.Local

variable (p : ℕ) [Fact p.Prime]

open Cardinal

public theorem cp_card : #ℂ_[p] = 𝔠 := by
  refine le_antisymm (PA.cardCp p) ?_
  have hp : Perfect (Set.univ : Set ℂ_[p]) := PerfectSpace.univ_perfect _
  obtain ⟨f,_,_,hi⟩ := hp.exists_nat_bool_injection Set.univ_nonempty
  simpa [mk_arrow] using mk_le_of_injective hi

public theorem cp_equiv : Nonempty (ℂ_[p] ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [cp_card]; exact aleph0_lt_continuum)
    (Cardinal.eq.mp (by rw [cp_card,mk_complex]))

public def π : BDPlus p →+* ℂ :=
  (cp_equiv p).some.toRingHom.comp (BDPlus.θ p).toRingHom

public lemma surjective_π : Function.Surjective (π p) :=
  (cp_equiv p).some.surjective.comp (BDPlus.θ_surj p)

public lemma jac_π : RingHom.ker (π p) ≤ Ideal.jacobson ⊥ := by
  intro x hx
  have h : BDPlus.θ p x = 0 := (cp_equiv p).some.injective
    ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
  apply Ideal.mem_jacobson_bot.mpr
  intro y
  rw [BDPlus.isUnit,map_add,map_mul,h,zero_mul,map_one,zero_add]
  exact one_ne_zero

@[expose] public def place : Qpbar p →+* ℂ := (π p).comp (algebraMap _ _)

end OAI.NumberTheory.Transcendence.Deep.Leading
