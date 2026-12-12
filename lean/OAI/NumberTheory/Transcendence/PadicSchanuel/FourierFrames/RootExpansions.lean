module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.FrameConstruction
import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.Branches
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Formal series for endpoint roots

Compatible nonzero endpoint roots determine unique formal expansions with the prescribed
constant coefficients and prescribed powers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open Polylogarithm Matrix PolyAction PowerSeries
open Equiv (Perm)
open scoped Kronecker

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}
variable [NeZero N]

lemma rooted_spec {f : ℂ⟦X⟧} {z : ℂ}
    (hz : z ≠ 0) (h : z ^ N = constantCoeff f) :
    constantCoeff (rootSeries N f z).val = z ∧ (rootSeries N f z).val ^ N = f := by
  -- Existence: adapt OAI.NumberTheory.Transcendence.MumfordTate.Puiseux.exists_root_unit,
  -- specifying the residue root.
  have hn := NeZero.ne N
  obtain ⟨v, hv, h'⟩ := HenselianRing.is_henselian (I := Ideal.span {X})
    _ (Polynomial.monic_X_pow_sub_C f hn) (C z)
    (by simp [Ideal.mem_span_singleton, X_dvd_iff, h])
    (by
      apply IsUnit.map
      rw [isUnit_iff_constantCoeff, map_sub, Polynomial.derivative_X_pow]
      simp [hz, hn])
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, constantCoeff_C] at h'
  have hvu : IsUnit v := by rw [isUnit_iff_constantCoeff, h']; exact hz.isUnit
  have hex : ∃ y : (PowerSeries ℂ)ˣ, constantCoeff y.val = z ∧ y.val ^ N = f :=
    ⟨hvu.unit, h', by simpa [Polynomial.IsRoot, sub_eq_zero] using hv⟩
  rw [rootSeries, dite_eq_left hex]
  exact hex.choose_spec

namespace EndpointRoots.Good

variable {a : EndpointRoots s c i N} {ζ : ℂ} (h : a.Good ζ)
include h

private lemma v_spec (j : s.Q) :
    constantCoeff ((a.expand ζ).v j).val = a.r j ∧
    ((a.expand ζ).v j).val ^ N = C (a.r j ^ N) + if j = i then X else 0 :=
  rooted_spec (h.r_ne j) (by split <;> simp)

lemma v_cc (j : s.Q) :
    constantCoeff ((a.expand ζ).v j).val = a.r j :=
  (v_spec h j).1

lemma v_expand_pow (j : s.Q) :
    ((a.expand ζ).v j).val ^ N = C (a.r j ^ N) + if j = i then X else 0 :=
  (v_spec h j).2

private lemma w_spec (e : s.Sheet c i (ZMod N)) :
    constantCoeff ((a.expand ζ).w e).val = a.w e ∧
    ((a.expand ζ).w e).val ^ N = 1 - C (ζ ^ (-e.2).val) *
      monoEval e.1.val (fun j => ((a.expand ζ).v j).val) := by
  refine rooted_spec (h.w_ne e) ?_
  rw [h.w_pow e, map_sub, map_one, map_mul, constantCoeff_C, map_monoEval]
  exact congrArg (fun r => 1 - ζ ^ (-e.2).val * monoEval e.1.val r)
    (funext h.v_cc).symm

lemma w_cc (e : s.Sheet c i (ZMod N)) :
    constantCoeff ((a.expand ζ).w e).val = a.w e :=
  (w_spec h e).1

lemma w_expand_pow (e : s.Sheet c i (ZMod N)) :
    ((a.expand ζ).w e).val ^ N = 1 - C (ζ ^ (-e.2).val) *
      monoEval e.1.val (fun j => ((a.expand ζ).v j).val) :=
  (w_spec h e).2

lemma v_eq (j : s.Q) (f : ℂ⟦X⟧) (hc : constantCoeff f = a.r j)
    (hp : f ^ N = C (a.r j ^ N) + if j = i then X else 0) :
    ((a.expand ζ).v j).val = f :=
  Radicals.eq_of_pow ((h.v_cc j).trans hc.symm) (by rw [h.v_cc j]; exact h.r_ne j)
    ((h.v_expand_pow j).trans hp.symm)

lemma v_of_ne {j : s.Q} (hj : j ≠ i) : ((a.expand ζ).v j).val = C (a.r j) :=
  h.v_eq _ _ (by simp) (by simp [hj])

lemma w_eq (e : s.Sheet c i (ZMod N)) (f : ℂ⟦X⟧) (hc : constantCoeff f = a.w e)
    (hp : f ^ N = 1 - C (ζ ^ (-e.2).val) *
      monoEval e.1.val (fun j => ((a.expand ζ).v j).val)) :
    ((a.expand ζ).w e).val = f :=
  Radicals.eq_of_pow ((h.w_cc e).trans hc.symm) (by rw [h.w_cc e]; exact h.w_ne e)
    ((h.w_expand_pow e).trans hp.symm)

end EndpointRoots.Good

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
