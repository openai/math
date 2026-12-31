module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Tests
import Mathlib.Tactic.LinearCombination

/-!
# Visibility and upgrading a seal

At modest (small) scale there is first a seal for the flat fee at
the passive-prefix flag. We'll later want the same state's more
expensive stamps, also including a reading of all passive letters.
The condition for this is that the latter reading has already
been recovered at appropriate cost.

The upgraded fee allows an arbitrary second bias; this is important
for combining with a returned constraint. From any upgraded
admissibility we prove secrecy of the body in the sense of levels,
the abstract visibility inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {P : Pad} {I J : Tags} {T : Tube.{0}} {z : Pt T} {m : ℕ} {ρ : H}

theorem blanket_sup (R K : Kernel P) :
    blanket (I := I) (R ⊔ K) = blanket R + blanket K :=
  funext fun _ => funext fun _ => Body.subgroup_sup ..

namespace Modest

variable {S : Sheet T P.paper I}

theorem flag (h : Modest P.paper) (R : Kernel P) : Bd (S.flag R) := S.bd_pos h _

theorem due (h : Modest P.paper) (F : Fee P) : Bd (F.due S) :=
  (h.flag _).add ((h.flag _).smul _)

theorem test (h : Modest P.paper) (F : Fee P) (A : Pack P I) (j : ℕ) :
    Bd (F.test S A j) :=
  (S.bd_pos h _).add (((h.flag _).smul _).add ((h.flag _).smul _))

end Modest

theorem Seal.finer {S : Sheet T P.paper I} {D : Sheet T P.paper J} {K R : Kernel P}
    (h : Seal D K R z m ρ) {f : Route I J} (hf : S.Finer D f) : Seal S K R z m ρ where
  bd := h.bd
  payment := h.payment
  cert := (Near.rfl.add (hf.flag K).symm).trans (h.cert.trans ((hf.flag R).smul m))

namespace Fee

variable (S : Sheet T P.paper I) (F : Fee P)

theorem flat_due (R : Kernel P) : (flat R).due S = S.flag R := by
  simp [due, flat, zero_pt]

theorem flat_extra (R : Kernel P) (j : ℕ) :
    (flat R).extra S j = (j-1) • S.flag R := by
  simp [extra, flat, zero_pt]

theorem extra_one : F.extra S 1 = F.bonus • S.flag F.reserve := by
  simp [extra, zero_pt]

theorem test_one (A : Pack P I) :
    F.test S A 1 = (flat F.reserve).test S A (F.bonus+1) := by
  simp [test, extra_one, flat_extra]

theorem test_reserve :
    (flat F.reserve).test S (blanket F.base) (F.bonus+1) = F.due S := by
  rw [← test_one, test, extra_one]; rfl

theorem diag : F.due S ⬝ F.due S = F.energy := by
  rw [due, add_self_pr, S.flag_diag, smul_pr, pr_smul, S.flag_diag,
    pr_smul, pr_comm, S.flag_of_le F.le]
  unfold energy
  ring

section pairing

variable (hp : Modest P.paper)
include hp

theorem flag_due (K : Kernel P) :
    S.flag K ⬝ F.due S =
      S.flag K ⬝ S.flag F.base + F.bonus * (S.flag K ⬝ S.flag F.reserve) := by
  obtain ⟨_, _, _, _, h, k⟩ := F.adapt_one (good_blanket (I := I) K)
  rw [← pr_smul]
  exact (k.pos S).pr_add (h.base.pos S) ((h.reserve.pos S).smul F.bonus) hp

theorem reserve_due :
    S.flag F.reserve ⬝ F.due S = (F.bonus + 1 : H) * weight F.reserve := by
  rw [F.flag_due S hp, S.flag_of_le F.le, S.flag_diag]
  ring

variable {F} {K : Kernel P}

theorem Joint.flag_base (h : F.Joint K) : S.flag K ⬝ S.flag F.base = weight F.reserve := by
  change _ ⬝ S.pos (blanket F.base) = _
  rw [S.flag_pos (hp.flag _) (good_blanket _), ← blanket_sup, S.level_blanket,
    show K ⊔ F.base = _ from h]

omit hp in
theorem Joint.le (h : F.Joint K) : K ≤ F.reserve :=
  le_sup_left.trans (le_of_eq h)

theorem Joint.flag_due (h : F.Joint K) :
    S.flag K ⬝ F.due S = (F.bonus + 1 : H) * weight F.reserve := by
  rw [F.flag_due S hp, h.flag_base S hp, pr_comm, S.flag_of_le h.le]
  ring

variable {A : Pack P I} {j : ℕ}

theorem flag_test (ha : Good A) (hi : A ≤ blanket F.base) (hj : 0 < j)
    (K : Kernel P) :
    S.flag K ⬝ F.test S A j =
      S.level (blanket K + A) + j * (S.flag K ⬝ F.due S) - S.flag K ⬝ S.flag F.base := by
  obtain ⟨_, _, _, _, _, h, a, k⟩ := F.adapt_pair ha hi (good_blanket K)
  rw [← pr_smul, ← (F.test_blanket S hj).pr' (hp.flag K),
    ← S.flag_pos (hp.flag _) ha]
  have h₁ : S.flag K ⬝ F.test S A j =
      S.flag K ⬝ S.pos A + S.flag K ⬝ F.extra S j :=
    (k.pos S).pr_add (a.pos S) (h.extra S j) hp
  have h₂ : S.flag K ⬝ F.test S (blanket F.base) j =
      S.flag K ⬝ S.flag F.base + S.flag K ⬝ F.extra S j :=
    (k.pos S).pr_add (h.base.pos S) (h.extra S j) hp
  rw [h₁, h₂]
  ring

theorem flag_test_of_le (ha : Good A) (hi : A ≤ blanket F.base) (hj : 0 < j)
    (hle : F.base ≤ K) :
    S.flag K ⬝ F.test S A j = j * (S.flag K ⬝ F.due S) := by
  have he : blanket K + A = blanket K :=
    le_antisymm (add_le_blanket le_rfl (hi.trans (blanket_mono hle)))
      (fun _ _ => Body.le_add_right ..)
  rw [flag_test S hp ha hi hj, he, S.level_blanket, S.flag_of_le hle]
  ring

theorem due_test (ha : Good A) (hi : A ≤ blanket F.base) (hj : 0 < j) :
    F.due S ⬝ F.test S A j = j * F.energy := by
  obtain ⟨_, _, _, _, h, a⟩ := F.adapt_one ha
  have h₁ : F.due S ⬝ F.test S A j =
      S.flag F.base ⬝ F.test S A j + (F.bonus • S.flag F.reserve) ⬝ F.test S A j :=
    (h.base.pos S).add_pr ((h.reserve.pos S).smul F.bonus) (h.test S a j) hp
  have h₂ : F.due S ⬝ F.due S =
      S.flag F.base ⬝ F.due S + (F.bonus • S.flag F.reserve) ⬝ F.due S :=
    (h.base.pos S).add_pr ((h.reserve.pos S).smul F.bonus) (h.due S) hp
  rw [← F.diag S, h₁, h₂, smul_pr, smul_pr, flag_test_of_le S hp ha hi hj le_rfl,
    flag_test_of_le S hp ha hi hj F.le]
  ring

theorem combo_test (ha : Good A) (hi : A ≤ blanket F.base) (hj : 0 < j) (m a : ℕ) :
    (m • S.flag F.reserve + a • F.due S) ⬝ F.test S A j =
      m * (j * ((F.bonus + 1 : H) * weight F.reserve)) + a * (j * F.energy) := by
  obtain ⟨_, _, _, _, h, d⟩ := F.adapt_one ha
  rw [← F.reserve_due S hp, ← flag_test_of_le S hp ha hi hj F.le, ← due_test S hp ha hi hj,
    ← smul_pr, ← smul_pr]
  exact ((h.reserve.pos S).smul m).add_pr ((h.due S).smul a) (h.test S d j) hp

end pairing

variable {S F} {y : Pt T} {A : Pack P I} {j : ℕ}

theorem Funded.change (h : F.Funded S z ρ) (hp : Modest P.paper) (hy : Near z y) :
    F.Funded S y ρ where
  bd := hy.symm.bd h.bd
  pay := by rw [← hy.pr (hp.due F)]; exact h.pay
  safe ha hi := by rw [← hy.pr (S.bd_neg hp _)]; exact h.safe ha hi

theorem Admits.change (h : F.Admits S z ρ A j) (hp : Modest P.paper) (hy : Near z y) :
    F.Admits S y ρ A j := by
  refine ⟨h.good, h.inside, h.pos, ?_⟩
  rw [← hy.pr (hp.test F _ _)]; exact h.bound

theorem stamp {K : Kernel P} (hp : Modest P.paper) (hj : F.Joint K)
    (hs : Seal S K F.reserve z m ρ)
    (ha : (flat F.reserve).Admits S z ρ (blanket F.base) (F.bonus + 1)) :
    F.Stamp S K z m ρ where
  modest := hp
  joint := hj
  proof := hs
  lower := by
    have h := ha.bound
    rwa [test_reserve, Nat.cast_add, Nat.cast_one] at h

namespace Stamp

variable {K : Kernel P} (h : F.Stamp S K z m ρ)
include h

theorem finer {S' : Sheet T P.paper J} {f : Route J I} (hf : S'.Finer S f) :
    F.Stamp S' K z m ρ where
  modest := h.modest
  joint := h.joint
  proof := h.proof.finer hf
  lower := by rw [← (hf.due F).pr' h.proof.bd]; exact h.lower

private theorem equal :
    z ⬝ F.due S = (F.bonus + 1 : H) * ρ ∧
      (z + S.flag K) ⬝ F.due S = z ⬝ F.due S + S.flag K ⬝ F.due S := by
  have eqn : (z + S.flag K) ⬝ F.due S = (F.bonus + 1 : H) * ρ + S.flag K ⬝ F.due S := by
    rw [h.proof.cert.pr (h.modest.due F), smul_pr, F.reserve_due S h.modest,
      h.joint.flag_due S h.modest]
    linear_combination -(F.bonus + 1 : H) * h.proof.payment
  rw [eqn]
  have hi := add_pr z (S.flag K) (F.due S)
  rw [eqn, add_le_add_iff_right] at hi
  rw [le_antisymm hi h.lower]
  exact ⟨rfl,rfl⟩

theorem exact_pay : z ⬝ F.due S = (F.bonus + 1 : H) * ρ := h.equal.1

theorem certificate (a : ℕ) :
    Near ((z + a • F.due S) + S.flag K) (m • S.flag F.reserve + a • F.due S) := by
  refine Near.trans ?_ (h.proof.cert.add .rfl)
  symm
  apply near_exchange
  rw [pr_smul, pr_smul, pr_smul, h.equal.2, mul_add]

/-- Secrecy consequence: no prefix visibility beyond what comes
from the passive constraint. -/
theorem visibility {a : ℕ} (hy : Near (z + a • F.due S) y)
    (ha : F.Admits S y (F.payment ρ a) A j) :
    S.level (blanket K + A) ≤ weight F.reserve := by
  have cert := (hy.symm.add Near.rfl).trans (h.certificate a)
  have hi := (add_le_add ha.bound le_rfl).trans (add_pr y (S.flag K) _)
  rw [cert.pr (h.modest.test ..), combo_test S h.modest ha.good ha.inside ha.pos,
    flag_test S h.modest ha.good ha.inside ha.pos,
    h.joint.flag_due S h.modest, h.joint.flag_base S h.modest, payment] at hi
  linear_combination hi - (j : H) * (F.bonus + 1 : H) * h.proof.payment

/-- Upgrade funding, with bias. -/
theorem funded (old : (flat F.reserve).Funded S z ρ)
    {a : ℕ} (hy : Near (z + a • F.due S) y) :
    F.Funded S y (F.payment ρ a) := by
  refine Funded.change ?_ h.modest hy
  refine ⟨old.bd.add ((h.modest.due _).smul _), ?_, ?_⟩
  · have hi := add_pr z (a • F.due S) (F.due S)
    rw [h.exact_pay, smul_pr, diag] at hi; exact hi
  intro B hb hi
  have hn {R : Kernel P} (hr : B ≤ blanket R) : S.flag R ⬝ S.neg B = 0 := by
    have he : blanket R + B = blanket R :=
      le_antisymm (add_le_blanket le_rfl hr) (fun _ _ => Body.le_add_right ..)
    rw [S.flag_neg (h.modest.flag _) hb, he, S.level_blanket, sub_self]
  have hr := hi.trans (blanket_mono F.le)
  refine le_trans (add_nonneg (old.safe hb hr) ?_) (add_pr ..)
  rw [smul_pr, due]
  refine mul_nonneg (Nat.cast_nonneg _) (le_trans ?_ (add_pr ..))
  rw [smul_pr, hn hi, hn hr, mul_zero, add_zero]

/-- Upgrade an old admissibility, now paying just once. -/
theorem admits (old : (flat F.reserve).Admits S z ρ A (F.bonus+1))
    (hi : A ≤ blanket F.base) {a : ℕ} (hy : Near (z + a • F.due S) y) :
    F.Admits S y (F.payment ρ a) A 1 := by
  refine Admits.change ?_ h.modest hy
  refine ⟨old.good, hi, Nat.zero_lt_one, ?_⟩
  apply le_trans _ (add_pr ..)
  rw [smul_pr, due_test S h.modest old.good hi Nat.zero_lt_one,
    Nat.cast_one, one_mul, one_mul, payment, test_one, add_le_add_iff_right]
  simpa only [Nat.cast_add, Nat.cast_one] using old.bound

end Stamp
end Fee

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
