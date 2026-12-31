module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIThin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Width-independence of slot UI

A fixed-depth capturing arrow (mono, generically iso) allows UI
comparison in both directions: its cokernel is killed, hence the
opposite mono exists after a line shift.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof

open ArithmeticIntersections Arith
open scoped Ac

open Filter

section

variable {R : Arith} {A B : R.Bundle}

private theorem epic {f : Mor A.obj B.obj} (hf : f.Monic) (hr : A.rank = B.rank) :
    (R.η.map f).Epic := by
  apply (len_faithful R.G).epic_of_rk
  rw [Length.rk_monic _ ((R.η_monic_iff _).mpr hf)]
  rw [Bundle.rank_eq_rk, Bundle.rank_eq_rk] at hr
  exact hr

variable {v : R.Place} {d : ℝ} {f : Mor A.obj B.obj}

/-- Backwards mono into the positive shift. -/
private theorem back (hf : f.Monic) (hk : v.Killed d f.range.quot) :
    ∃ g : Mor B.obj (v.shift d A.obj), g.Monic := by
  have ex := (v.shift_exact d).map_exact f.exact_range
  have zero : v.trans 0 d B.obj ≫ₐ (v.shift d).map f.range.proj = 0 := by
    rw [← v.trans_nat, hk.2, Mor.seq_zero]
  let g := ex.lift ((v.shift_exact d).map_monic hf) _ zero
  have mg : g.Monic :=
    Mor.Monic.of_seq (g := (v.shift d).map f) (by
      unfold g
      rw [ex.lift_seq]
      exact v.trans_monic hk.1 _)
  let i := v.shiftUnitIso.app B.obj
  exact ⟨_,i.inv_monic.seq mg⟩

private theorem back_neg (hf : f.Monic) (hr : A.rank = B.rank)
    (hk : v.Killed d f.range.quot) :
    ∃ g : Mor ((B.tensor (v.lineBundle (-d))).obj) A.obj, (R.η.map g).Epic := by
  obtain ⟨g,hg⟩ := back hf hk
  let i := ((v.shiftMulIso (add_neg_cancel d)).app A.obj).trans (v.shiftUnitIso.app A.obj)
  refine ⟨_, epic (((v.shift_exact (-d)).map_monic hg).seq i.hom_monic) ?_⟩
  change R.rank (B.gen ⊗ₒ tUnit R.G) = _
  rw [R.rank_tensor, R.rank_unit, mul_one]
  exact hr.symm

end

variable {I : Type} {U : UFrame I} {R : I → Arith}

private theorem ui_compare [DeviationAPI] [∀ i, Compatible (R i)]
    {A B : ∀ i, (R i).Bundle} (f : ∀ i, Mor (A i).obj (B i).obj)
    (hf : ∀ i, (f i).Monic) (hr : ∀ i, (A i).rank = (B i).rank)
    (v : ∀ i, (R i).Place) (hv : ∀ i, (v i).weight = 1) (d : ℝ)
    (hk : ∀ i, (v i).Killed d (f i).range.quot) :
    UI U A ↔ UI U B := by
  have line (t : ℝ) : UI U (fun i => (v i).lineBundle t) :=
    UI.lineBound v _ ⟨|t|, .of_forall fun i => by rw [hv, one_mul]⟩
  constructor
  · intro h
    refine h.sandwich (h.tensor (line d)) (.of_forall fun i => ?_)
    obtain ⟨g,hg⟩ := back (hf i) (hk i)
    exact ⟨_, g, epic (hf i) (hr i), hg⟩
  · intro h
    refine (h.tensor (line (-d))).sandwich h (.of_forall fun i => ?_)
    obtain ⟨g,hg⟩ := back_neg (hf i) (hr i) (hk i)
    exact ⟨g, _, hg, hf i⟩

theorem ui_width [DeviationAPI] [ETape.DepthAPI] [∀ i, Full (R i)]
    {P : ∀ i, PrimePlaces (R i)} {L : ℝ} {A : ∀ i, ETape (P i) L}
    (h : ∀ i, (A i).Valid) (X : Box L) (u w : ℝ) :
    UI U (fun i => (A i).S X u) ↔ UI U (fun i => (A i).S X w) := by
  wlog hw : w ≤ u generalizing w u
  · exact (this _ _ (le_of_not_ge hw)).symm
  let p := Classical.arbitrary Nat.Primes
  have hd : 0 ≤ X.upperDepth p (u - w) :=
    mul_nonneg (add_nonneg (sub_nonneg.mpr hw)
      (mul_nonneg X.pos.le (logPrime_pos p).le)) X.band.upper_pos.le
  have iso (i) := ((h i).sharp p X hw).generic
  refine ui_compare (fun i => (A i).radS p X w u)
    (fun i => ((R i).η_monic_iff _).mp (iso i).monic)
    (fun i => by rw [(h i).rankS, (h i).rankS])
    (fun i => (P i).place p)
    (fun i => (h i).places.weight (Set.mem_univ p)) (X.upperDepth p (u-w)) ?_
  exact fun i => (((P i).place p).capturesLoss_iff (iso i) hd).mp
    ((h i).depthLaws.capture p X hw)

end OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof
