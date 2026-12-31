module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Pilot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CutBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic

/-!
# Passing pins to the limit

After amplifying, each k-arrow has vanishing defects in rank and degree.
Hence the pin sequence limits to the same object as its target, with the
arrow passing to identity.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open Filter Topology

variable {R : Arith} {P : PrimePlaces R} {t : Terrain} {L : ℝ}

namespace Pilot

variable (r : Pilot t P L) {A A' B B' : ETape P L}

private lemma fixed_deg (hA : A.Valid) (X : t.Frame L) :
    Tendsto (fun n => (A.S X (r.u n)).deg) atTop (𝓝 (A.S X 0).deg) := by
  simp_rw [fun n => hA.runsAt_deg X (r.u n)]
  simpa only [zero_mul, add_zero] using
    tendsto_const_nhds (x := (A.S X 0).deg) |>.add
      (r.small.mul_const (-(A.mult * X.val.moment)))

private lemma deg_nonpos (hB : B.Valid) (X : t.Frame L) (n) (h : X.val.mass < r.u n) :
    (B.S X (r.u n)).deg ≤ 0 := by
  have h₁ : ((B.S X (r.u n)).deg : EReal) ≤
      (B.T (r.u n)).d (B.evG X (r.u n)).range :=
    Bundle.le_d_iff_monic.mpr
      ⟨_, _, (hB.ev_sat h).monic, rfl, le_rfl⟩
  exact_mod_cast h₁.trans ((hB.neutral (r.pos n).le).nonpos _)

variable (D : Tiny t L r.u)

private lemma tiny_deg (hB : B.Valid) :
    Tendsto (fun n => (B.S (D.cell n) (r.u n)).deg / r.u n) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := hB.price
  have h := ((D.moment.const_mul B.mult).mul (r.small.add (D.price.const_mul c))).neg
  simp only [mul_zero, add_zero, neg_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro n
    have h₁ := div_le_div_of_nonneg_right (neg_le_neg (hc (D.cell n) (r.u n))) (r.pos n).le
    convert h₁ using 1 <;> ring
  · exact fun n => div_nonpos_of_nonpos_of_nonneg
      (r.deg_nonpos hB _ n (D.broad n)) (r.pos n).le

abbrev pin (A B : ETape P L) (X : t.Frame L) (n) :=
  (r.w n).pin A B (D.cell n) X

abbrev source (A B : ETape P L) (X : t.Frame L) (n) :=
  (r.pin D A B X n).Q

lemma pinGood (hA : A.Valid) (hB : B.Valid) (X : t.Frame L) (n) :
    (r.w n).PinGood A B (D.cell n) X :=
  (r.good n).pin hA hB (D.broad n) X

lemma tendsto_source_rank (hA : A.Valid) (hB : B.Valid) (X : t.Frame L) :
    Tendsto (fun n => (r.H n).rank * (r.source D A B X n).rank) r.U.f
      (𝓝 (B.mult * A.mult * X.val.mass)) := by
  have h := ((D.ratio.mono_left r.free).const_mul B.mult).mul_const (A.mult * X.val.mass)
  rw [mul_one, ← mul_assoc] at h
  refine h.congr (fun n => ?_)
  rw [r.rank, (r.pinGood D hA hB X n).rank]
  ring

private lemma rank_defect (hA : A.Valid) (hB : B.Valid) (X : t.Frame L) :
    Tendsto (fun n => (r.H n).rank * ((r.series A B X 0 n).rank -
      (r.source D A B X n).rank)) r.U.f (𝓝 0) := by
  have h := (r.tendsto_source_rank D hA hB X).const_sub (B.mult * A.mult * X.val.mass)
  rw [sub_self] at h
  refine h.congr (fun n => ?_)
  have eq : (r.series A B X 0 n).rank =
      (r.coeffs B n).rank * (A.S X 0).rank := R.rank_tensor ..
  rw [mul_sub, eq, hA.rankS, ← mul_assoc _ (r.coeffs B n).rank, r.mul_rank_coeff hB, mul_assoc]

private lemma degree_defect (hA : A.Valid) (hB : B.Valid) (X : t.Frame L) :
    Tendsto (fun n => (r.H n).rank * ((r.series A B X 0 n).deg -
      (r.source D A B X n).deg)) r.U.f (𝓝 0) := by
  have h := (((D.ratio.const_mul B.mult).mul (r.fixed_deg hA X)).add
    ((r.tiny_deg D hB).const_mul (A.mult * X.val.moment))).const_sub
    (B.mult * (A.S X 0).deg)
  rw [mul_zero, mul_one, add_zero, sub_self] at h
  refine (h.mono_left r.free).congr (fun n => ?_)
  have e : (r.coeffs B n).deg = 0 := (hB.neutral (r.pos n).le).deg
  rw [mul_sub, series, deg_tensor, e, zero_mul, add_zero,
    ← mul_assoc, r.mul_rank_coeff hB, r.rank, (r.pinGood D hA hB X n).deg]
  ring

lemma exists_pinRep (hA : A.Valid) (hB : B.Valid) (X : t.Frame L) :
    ∃ q : Rep r.p r.H (r.source D A B X) ((r.mix A B).S X 0),
      q.mor (r.slot A hB X 0) (fun n => (r.pin D A B X n).k) = aid _ :=
  (r.slot A hB X 0).align (fun n => (r.neutral n).deg) _
    (Eventually.of_forall fun n => (r.pinGood D hA hB X n).monic)
    (r.rank_defect D hA hB X) (r.degree_defect D hA hB X)

def pinRep (hA : A.Valid) (hB : B.Valid) (X : t.Frame L) :
    Rep r.p r.H (r.source D A B X) ((r.mix A B).S X 0) :=
  (r.exists_pinRep D hA hB X).choose

lemma pinRep_mor (hA : A.Valid) (hB : B.Valid) (X : t.Frame L) :
    (r.pinRep D hA hB X).mor (r.slot A hB X 0) (fun n => (r.pin D A B X n).k) = aid _ :=
  (r.exists_pinRep D hA hB X).choose_spec

variable (hA : A.Valid) (hB : B.Valid) (X : t.Frame L)

lemma pinRep_read (x : (A.S X 0).Cut) :
    (r.pinRep D hA hB X).Cut (fun n => (r.pin D A B X n).read x)
      (home P r.m (r.N B) A X 0 x) := by
  have h := (r.slot_cut hB x).pull (r.pinRep D hA hB X) (fun n => (r.pin D A B X n).k)
  rw [pinRep_mor, Bundle.map_aid, Mor.aid_pull] at h
  exact h

lemma pinRep_push {x : ∀ n, (r.source D A B X n).Cut} {d : ((r.mix A B).S X 0).Cut}
    (hx : (r.pinRep D hA hB X).Cut x d) :
    (r.slot A hB X 0).Cut (fun n => (r.pin D A B X n).kG.push (x n)) d := by
  have h := hx.push (r.slot A hB X 0) (fun n => (r.pin D A B X n).k)
  rw [pinRep_mor, Bundle.map_aid, Mor.aid_push] at h
  exact h

lemma pinRep_lift (hA' : A'.Valid) (hB' : B'.Valid) (X')
    {l : ∀ n, Mor (r.source D A B X n).obj (r.source D A' B' X' n).obj}
    {f : ∀ n, Mor (r.series A B X 0 n).obj (r.series A' B' X' 0 n).obj}
    (hl : ∀ᶠ n in r.U.f, l n ≫ₐ (r.pin D A' B' X' n).k = (r.pin D A B X n).k ≫ₐ f n) :
    (r.pinRep D hA hB X).mor (r.pinRep D hA' hB' X') l =
      (r.slot A hB X 0).mor (r.slot A' hB' X' 0) f := by
  refine (Mor.seq_aid _).symm.trans (Eq.trans ?_ (Mor.aid_seq _))
  rw [← pinRep_mor r D hA' hB' X', ← pinRep_mor r D hA hB X,
    ← Rep.mor_seq, ← Rep.mor_seq]
  exact Rep.mor_congr _ _ hl

variable [GoodModelAPI] (q : Nat.Primes) (a b : ℝ)

local notation "F" => P.reduce q a b

lemma pinRep_winMor :
    (r.pinRep D hA hB X).winMor (r.slot A hB X 0) (r.br q)
      (fun n => (F).map (r.pin D A B X n).k) = aid _ := by
  rw [Rep.winMor_reduce, pinRep_mor, AF.map_aid]

lemma pinRep_view (x : Sb (F (A.S X 0).obj)) :
    (r.pinRep D hA hB X).win (r.br q) (fun n => (r.pin D A B X n).view (P.place q) a b x) =
      spot P r.m (r.N B) A X 0 q a b x := by
  have h := (r.pinRep D hA hB X).win_pull (r.slot A hB X 0) (r.br q)
    (fun n => (F).map (r.pin D A B X n).k)
    (fun n => (P.place q).rgt a b (r.coeffs B n) (A.S X 0) x)
  rw [pinRep_winMor, slot_win, Mor.aid_pull] at h
  exact h

lemma pinRep_winLift (hA' : A'.Valid) (hB' : B'.Valid) (X')
    {l : ∀ n, Mor (F (r.source D A B X n).obj) (F (r.source D A' B' X' n).obj)}
    {f : ∀ n, Mor (F (r.series A B X 0 n).obj) (F (r.series A' B' X' 0 n).obj)}
    (hl : ∀ᶠ n in r.U.f, l n ≫ₐ (F).map (r.pin D A' B' X' n).k =
      (F).map (r.pin D A B X n).k ≫ₐ f n) :
    (r.pinRep D hA hB X).winMor (r.pinRep D hA' hB' X') (r.br q) l =
      (r.slot A hB X 0).winMor (r.slot A' hB' X' 0) (r.br q) f := by
  refine (Mor.seq_aid _).symm.trans (Eq.trans ?_ (Mor.aid_seq _))
  rw [← pinRep_winMor r D hA' hB' X', ← pinRep_winMor r D hA hB X,
    ← Rep.winMor_seq, ← Rep.winMor_seq]
  exact Rep.winMor_congr _ _ _ hl

end Pilot

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
