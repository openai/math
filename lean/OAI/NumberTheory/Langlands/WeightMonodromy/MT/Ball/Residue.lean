module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample
public import OAI.NumberTheory.Langlands.LocalFieldIntegers
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Residue

Depth-zero ball: algebraic closure; identify chosen model with
the usual residue field.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ball

open Polynomial

variable (p : ℕ) [Fact p.Prime]

private lemma algClosed {K R : Type} [Field K] [IsAlgClosed K] [Field R]
    (V : ValuationSubring K) (f : V →+* R) (hf : Function.Surjective f) :
    IsAlgClosed R := by
  refine IsAlgClosed.of_exists_root _ fun P hp hi => ?_
  obtain ⟨Q,e,hd,hm⟩ := lifts_and_degree_eq_and_monic (f := f) (map_surjective f hf P) hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (Q.map (algebraMap V K)) (by
    rw [hm.degree_map,hd]
    exact hi.degree_pos.ne')
  rw [IsRoot,eval_map] at hx
  have : IsIntegral V x := ⟨Q,hm,hx⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  rw [eval₂_at_apply] at hx
  have hy : Q.eval y = 0 := Subtype.ext hx
  exact ⟨f y, by rw [← e,eval_map,eval₂_at_apply,hy,map_zero]⟩

public instance : IsAlgClosed (Ball p 0) :=
  algClosed (integers (Cp p)) (proj p 0) (surj p 0)

private def red : Whole p →+* resField (Cp p) :=
  IsLocalRing.residue (integers (Cp p))

private def send : Ball p 0 →+* resField (Cp p) :=
  (proj p 0).liftOfSurjective (surj p 0) ⟨red p,by
    intro x hx
    rw [RingHom.mem_ker] at hx
    change IsLocalRing.residue (integers (Cp p)) x = 0
    erw [IsLocalRing.residue_eq_zero_iff,integers.mem_maximalIdeal]
    exact norm_lt hx⟩

private lemma send_proj (x : Whole p) : send p (proj p 0 x) = red p x :=
  RingHom.liftOfSurjective_comp_apply ..

public def resEquiv : Ball p 0 ≃+* resField (Cp p) :=
  RingEquiv.ofBijective (send p) ⟨(send p).injective, by
    intro y
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨_,send_proj p x⟩⟩

public lemma resEquiv_proj (x : Whole p) :
    resEquiv p (proj p 0 x) = IsLocalRing.residue (integers (Cp p)) x :=
  send_proj p x

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ball
