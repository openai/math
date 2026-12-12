module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.Recovery
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ConjugateFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitArithmetic


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts

open Filter Set Metric
open scoped Topology Matrix.Norms.Frobenius
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {Ω I : Type}

open Matrix LimitStates OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

public theorem tape_flip (F : Tape ℂ I) :
    ∃ G : Tape ℂ I, ∀ p x, x ∈ F p ↔ star x ∈ G p :=
  ⟨fun p => (F p).comap (starLinearEquiv ℂ).toLinearMap,
    fun p x => by change _ ↔ star (star x) ∈ F p; simp⟩

public theorem reflect_fits [Fintype I] {u : Ultrafilter Ω} {F G : Tape (UltraGerm u ℂ) I}
    (r : Reflect F G) {N} (h : Fits N F) : Fits N G := by
  classical
  obtain ⟨_,_,s⟩ := exists_shows h.finite
  exact (s.reflect r).fits_iff.mpr (s.fits_iff.mp h)

@[expose] public section
variable (I : Type) [Fintype I] [DecidableEq I]

/-- Signs of conjugation as integer matrix on the real wire (or label). -/
def signs : Matrix (I × Bool) (I × Bool) ℤ :=
  diagonal fun i => if i.2 then -1 else 1

lemma signs_unit : IsUnit (signs I).det := by
  rw [signs,det_diagonal]
  exact Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one (fun i _ => by split_ifs <;> simp)

/-- Reduction on labels. -/
def flipBand [Digit] (J : Region) :
    Labels (J.all (I × Bool)) ≃+ Labels (J.all (I × Bool)) :=
  J.aut (signs_unit I)

structure Optics [Arena.Facts] [Digit] : Prop where
  matrix : (signs I).map Int.cast = conjMatrix I
  pad {A : Arena} [A.FlagInterpolation] [A.Fold] {t} (J : Region) (x : ComplexState A t I) :
    x.conj.restrict (J.all _) = run (flipBand I J).toEquiv (x.restrict (J.all _)) ∧
    ∀ {d}, IsUnit (scaleD d) → x.conj.wire (scaleD d) = (x.wire (scaleD d)).conj
  iso (A : Arena) (J : Region) :
    let f := run (flipBand I J).toEquiv (X := A)
    Function.Surjective f ∧ Isometry f ∧ WMap f
  mega {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t} (H) (x : ComplexBand B t I) :
    x.conj.onBand H =
      (x.onBand H).relabel (fun i => (flipBand I (H i)).toEquiv) ∧
    ∀ {d}, (∀ᶠ i in B.U, IsUnit (scaleD (d i))) →
      returnToLattice d x.conj = (returnToLattice d x).conj ∧
      bracket d H x.conj =
        (bracket d H x).relabel (fun i => (flipBand I (H i)).toEquiv)
  negative {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t} {S : Station B t}
      (f : S.Facets I) {ξ} (tr : Trick I S ξ)
      {F G} (fits : Fits S.N F) (r : Reflect F G) :
    (front S ξ F).conj = S.face .minus G ⊓ S.bulb I ξ.s ∧
    (hold S ξ F).conj = S.face .minus G ⊓ S.veil I ξ.s

end

public class ConjugateFrameLaws : Prop extends Arena.Facts where
  optics [Digit] (I : Type) [Fintype I] [DecidableEq I] : Optics I

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts
