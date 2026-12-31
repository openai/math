module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Booth
public import OAI.NumberTheory.Langlands.SSQGrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.Sq.SqLength

/-! # Raw kernels on renewed boxes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

lemma Kit.dark (k : Kit l m) (A w) : Tape.IsSlotKernel (l.slotK A w) A 1 :=
  k.mult ▸ k.label.slot_laws k.tape A w

namespace Cert

open CategoryTheory.Langlands

variable {k : Kit l m} {X : m.H.Bundle} (q : Cert k X)
variable {A B : Box L} {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

lemma rank_pre :
    rk (q.pre ⊤) - rk (q.pre ⊥) = X.rank := by
  rw [← q.here_hi, ← q.here_lo, ← q.here.gen.len_eq]
  exact (down m).rank_eq _

variable (A w)

/-- Kernel with wire coefficient. -/
def screen (f : Profile G) : (q.C.tensor (t.S A w)).Cut :=
  (tLeft q.C.gen).sub (l.slotK A w f)

/-- Renewed kernel. -/
def glaze (f : Profile G) : (showpiece l X A w).Cut :=
  (q.booth A w).gen.push (q.screen A w f)

lemma screen_clip (f) :
    q.screen A w (f ⊓ A.profile) = q.screen A w f := by
  rw [screen,screen,(k.dark ..).clip]

lemma screen_sup (f g) :
    q.screen A w (f ⊔ g) = q.screen A w f ⊓ q.screen A w g := by
  unfold screen
  rw [(k.dark ..).sup,(tLeft_exact _).sub_inf]

lemma screen_inf (f g) :
    q.screen A w (f ⊓ g) = q.screen A w f ⊔ q.screen A w g := by
  unfold screen
  rw [(k.dark ..).inf,(tLeft_exact _).sub_sup]

lemma restrict {f} (h : f ≤ A.profile) (x : X.Cut) :
    slotJet l m.sample A w q.C (q.pre x) ⊔ q.screen A w f =
      Jet.jet l m.sample (.slot A) w f q.C (q.pre x) :=
  (k.spec.lift (P₀ := .slot A) le_rfl).restrict (q.core x) h

lemma screen_gap (x : X.Cut) (f) :
    gap (slotJet l m.sample A w q.C (q.pre x)) (q.screen A w f) =
      (f ⊓ A.profile).mass * rk (q.pre x) := by
  rw [← q.screen_clip, gap_eq, q.restrict A w inf_le_right,
    (k.spec.lift (P₀ := .slot A) inf_le_right).rank (q.core x), k.mult, one_mul]
  exact add_sub_cancel_left ..

lemma glaze_rank (f) :
    rk (⊤ : (showpiece l X A w).Cut) - rk (q.glaze A w f) =
      X.rank * (f ⊓ A.profile).mass := by
  rw [glaze, Sb.rk_top, Sq.gap_hi_lo, booth_hi, booth_lo, screen_gap, screen_gap,
    ← mul_sub, q.rank_pre, mul_comm]

lemma glaze_split (f g) :
    q.screen A w f ⊓ q.screen A w g ⊔ (q.booth A w).gen.lo =
      (q.screen A w f ⊔ (q.booth A w).gen.lo) ⊓ (q.screen A w g ⊔ (q.booth A w).gen.lo) := by
  apply Sq.split_lo
  rw [booth_lo, ← screen_sup, ← screen_inf,
    screen_gap, screen_gap, screen_gap, screen_gap, ← add_mul, ← add_mul]
  have h := Profile.mass_sup_add_mass_inf (f ⊓ A.profile) (g ⊓ A.profile)
  rw [← inf_sup_right, inf_inf_inf_comm f _ g, inf_idem] at h
  rw [← h, add_comm]

lemma glaze_sup (f g) :
    q.glaze A w (f ⊔ g) = q.glaze A w f ⊓ q.glaze A w g := by
  unfold glaze
  rw [screen_sup]
  exact Sq.push_inf _ (q.glaze_split ..)

lemma glazing : Tape.IsSlotKernel (q.glaze A w) A X.rank where
  nonneg := ((len m.H.G).nonneg X.gen)
  zero := by rw [glaze, screen, (k.dark ..).zero, AF.sub_top, Sq.push_top]
  profile := by rw [glaze, screen, (k.dark ..).profile, AF.sub_bot, Sq.push_bot]
  rank := q.glaze_rank A w
  sup := q.glaze_sup A w
  gap_le f g := by
    have h : gap (q.glaze A w f) (q.glaze A w g) =
        X.rank * gap (l.slotK A w f) (l.slotK A w g) := by
      have dif (a b c : ℝ) : b - c = a-c-(a-b) := by ring
      let j := k.dark A w
      rw [gap,gap,← q.glaze_sup,← j.sup, dif
        (rk (⊤ : (showpiece l X A w).Cut)), q.glaze_rank, q.glaze_rank, ← mul_sub,
        dif (rk (⊤ : (t.S A w).Cut))
          (rk (l.slotK A w f)) _, j.rank, j.rank, one_mul, one_mul]
    exact h.trans_le (mul_le_mul_of_nonneg_left
      (((k.dark ..).gap_le ..).trans_eq (one_mul _)) ((len m.H.G).nonneg X.gen))

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
