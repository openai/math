module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Cusp
import OAI.NumberTheory.Transcendence.Modularity.Switch.Residual
import OAI.NumberTheory.Transcendence.Modularity.EC.Torsion
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
# Local Tate trace at a cusp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Arith Arith.Local Module TateCurve

namespace Cusp

variable {q : Nat.Primes}

section
open PowerSeries

variable [TateCurveTheory] (i : ℤ⟦X⟧ →+* ℚ_[q]) (hi : IsUnit (i X))
    (p : Nat.Primes) (g : GQp q)

private lemma trace_galTor (n : ℕ) :
    LinearMap.trace (ZMod (p.val ^ n)) _ ((curve i hi).galTor _ g) =
      PadicInt.toZModPow n (cycQ p (loc q g)).val + 1 := by
  let N := p.val ^ n
  have : NeZero N := ⟨pow_ne_zero _ p.2.ne_zero⟩
  let j := (algebraMap ℚ_[q] (Qpbar q)).comp i
  have hj : IsUnit (j X) := hi.map (algebraMap _ (Qpbar q))
  have hg (x) : g (j x) = j x := g.commutes _
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (j X) (NeZero.pos N)
  obtain ⟨z,hz⟩ : ∃ z : qbar, IsPrimitiveRoot z N := HasEnoughRootsOfUnity.exists_primitiveRoot _ _
  let a := PadicInt.toZModPow n (cycQ p (loc q g)).val
  have gz : g (embed q z) = embed q z ^ a.val := by
    rw [← resQ_apply, cycQ_spec p _ hz.pow_eq_one, map_pow]
    rfl
  have hz' := hz.map_of_injective (embed q).injective
  obtain ⟨d,-,gd⟩ := hz'.eq_pow_of_pow_eq_one (ξ := g s / s)
    (by rw [div_pow, ← map_pow, hs, hg, div_self hj.ne_zero])
  have gs : g s = embed q z ^ d * s := by
    have : s ≠ 0 := by
      rintro rfl
      exact hj.ne_zero (hs.symm.trans (zero_pow (NeZero.ne _)))
    exact (div_eq_iff this).mp gd.symm
  obtain ⟨b,hb⟩ := TateCurveTheory.basis j hj N hz' hs
  obtain ⟨h₀,h₁⟩ := hb g.toRingHom (RingHom.ext hg) _ _ gz gs
  let B : Basis (Fin 2) (ZMod N) (((curve i hi).map (algebraMap _ (Qpbar q))).torsion N) := b
  have h0 : (curve i hi).galTor N g (B 0) = a.val • B 0 := Subtype.ext h₀
  have h1 : (curve i hi).galTor N g (B 1) = B 1 + d • B 0 := Subtype.ext h₁
  rw [LinearMap.trace_eq_matrix_trace _ B, Matrix.trace_fin_two, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, h0, h1]
  simp [a]

lemma trace_curve :
    (curve i hi).trTate p g = (cycQ p (loc q g)).val + 1 := by
  let E := (curve i hi).map (algebraMap _ (Qpbar q))
  refine PadicInt.ext_of_toZModPow.mp (fun n => ?_)
  obtain ⟨b⟩ := tate_basis E (Nat.cast_ne_zero.mpr p.2.ne_zero)
  rw [map_add, map_one, ← trace_galTor i hi]
  exact ((curve i hi).trTate_mod (E.nsmul_surjective p.2.ne_zero) b _ _).symm

end

variable [TateCurveTheory] (c : Cusp q) {p : Nat.Primes}

lemma trace (g : GQp q) :
    c.eqn.t p g = (cycQ p (loc q g)).val + 1 := by
  rw [Equation.t, eqn_generic, trace_curve]

lemma unip (hne : q ≠ p) : Recipe.Unip (c.eqn.t p) := by
  intro g hg
  rw [trace, loc, cycQ_inertia _ hg (fun e => hne (Subtype.ext e)),
    Units.val_one, one_add_one_eq_two]

lemma trace_Frob (hne : q ≠ p) : c.eqn.t p (Frob q) = q.val + 1 := by
  rw [trace, ← FrobQ, cycQ_FrobQ hne]

end Cusp
end OAI.NumberTheory.Transcendence.Modularity.EC
