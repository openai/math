module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Fee
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Press
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Admissibility calculus

Weighted tests obey identities on two-chain pages, which allow
enlarging and intersecting constraints. Enlarging a hidden body
amounts to adding a negative test for a complement; i.e., discarding
some visibility. Intersection of two hidden bodies is achieved by
a two-chain uncrossing followed by discarding a complement. The
latter costs the sum of multiplicities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {P : Pad} {I : Tags}

theorem blanket_mono : Monotone (blanket (P := P) (I := I)) :=
  fun _ _ h => pack_mono (fun n _ => h n)

theorem good_blanket (R : Kernel P) : Good (blanket (I := I) R) := good_pack _

theorem soft_blanket (R : Kernel P) : Soft (blanket (I := I) R) := soft_pack _

theorem add_le_blanket {A B : Pack P I} {R : Kernel P}
    (ha : A ≤ blanket R) (hb : B ≤ blanket R) : A+B ≤ blanket R :=
  add_le_pack ha hb

theorem meet_le_blanket {A B : Pack P I} {R : Kernel P}
    (ha : A ≤ blanket R) : meet A B ≤ blanket R :=
  meet_le_pack ha

variable {T V : Tube.{0}} {S : Sheet T P.paper I} {F : Fee P}
  {p : Press P.paper I} {A B C : Pack P I} {j k : ℕ}

namespace Press

structure Shows (p : Press P.paper I) (F : Fee P) (r t : p.Window) : Prop where
  base : p.Depicts r (blanket F.base)
  reserve : p.Depicts t (blanket F.reserve)

namespace Shows

variable {r t a : p.Window} (S)

theorem due (h : p.Shows F r t) :
    p.Has S (F.due S) (p.mark r + F.bonus • p.mark t) :=
  (h.base.pos S).add ((h.reserve.pos S).smul _)

theorem extra (h : p.Shows F r t) (j : ℕ) :
    p.Has S (F.extra S j) ((j-1) • p.mark r + (j * F.bonus) • p.mark t) :=
  ((h.base.pos S).smul _).add ((h.reserve.pos S).smul _)

theorem test (h : p.Shows F r t) (ha : p.Depicts a A) (j : ℕ) :
    p.Has S (F.test S A j)
      (p.mark a + ((j-1) • p.mark r + (j * F.bonus) • p.mark t)) :=
  (ha.pos S).add (h.extra S j)

/-- Adding a negative test hides a direct summand. -/
theorem drop (h : p.Shows F r t) {b : p.Window}
    (ha : p.Depicts a A) (hb : p.Depicts b B) (hj : meet A B = 0) (j : ℕ) :
    Near (F.test S A j + S.neg B) (F.test S (A+B) j) := by
  have hn : Near (F.test S A j + S.neg B) (F.test S (A+B) j + S.neg (meet A B)) := by
    refine ((h.test S ha j).add (hb.neg S)).compare
      ((h.test S (ha.add hb) j).add ((ha.meet hb).neg S)) ?_
    linear_combination (norm := abel) -p.mark_union_add a b
  rw [hj] at hn
  simpa only [add_zero] using hn.trans (Near.rfl.add S.neg_zero)

end Shows
end Press

namespace Fee

theorem adapt_pair (F : Fee P) (ha : Good A) (haF : A ≤ blanket F.base) (hb : Good B) :
    ∃ (p : Press P.paper I) (r t a b : p.Window),
      p.Shows F r t ∧ p.Depicts a A ∧ p.Depicts b B := by
  obtain ⟨p, _, a, r, t, b, _, a', r', t', b'⟩ :=
    adapt_four ha ha (good_blanket _) (good_blanket _) hb le_rfl haF (blanket_mono F.le)
  exact ⟨p, r, t, a, b, ⟨r', t'⟩, a', b'⟩

theorem adapt_one (F : Fee P) (ha : Good A) :
    ∃ (p : Press P.paper I) (r t a : p.Window), p.Shows F r t ∧ p.Depicts a A := by
  obtain ⟨p, r, t, _, a, h, _, a'⟩ := F.adapt_pair (good_blanket _) le_rfl ha
  exact ⟨p,r,t,a,h,a'⟩

section

variable (F S)

theorem test_similar (h : Similar A B) (j : ℕ) :
    Near (F.test S A j) (F.test S B j) := (h.pos S).add .rfl

/-- Neutral test for the base reading. -/
theorem test_blanket (hj : 0 < j) :
    Near (F.test S (blanket F.base) j) (j • F.due S) := by
  obtain ⟨p, r, t, _, h, _⟩ := F.adapt_one (good_blanket (I := I) F.base)
  refine (h.test S h.base j).compare ((h.due S).smul j) ?_
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  module

theorem test_add (ha : Good A) (hj : 0 < j) (k : ℕ) :
    Near (F.test S A (j+k)) (F.test S A j + k • F.due S) := by
  obtain ⟨_, _, _, _, h, a⟩ := F.adapt_one ha
  refine (h.test S a _).compare ((h.test S a j).add ((h.due S).smul k)) ?_
  rw [show j+k-1 = (j-1)+k by omega]
  module

/-- Take a body independent of the base reading and join the
information to the base; this intersects kernels. -/
theorem test_inf (ha : Soft A) (hfull : A + blanket F.base = ⊤) (hj : 0 < j) :
    Near (F.test S (A ⊓ blanket F.base) j) (S.pos A + j • F.due S) := by
  apply (F.test_similar S (ha.similar_inf (soft_blanket _)).symm j).trans
  refine Near.trans ?_ (Near.rfl.add (F.test_blanket S hj))
  have hz : Near (S.pos (A + blanket F.base)) 0 := by rw [hfull]; exact S.pos_top
  suffices h : Near
      (S.pos (A + blanket F.base) + F.test S (meet A (blanket F.base)) j)
      (S.pos A + F.test S (blanket F.base) j) by
    simpa only [zero_add] using (hz.symm.add .rfl).trans h
  obtain ⟨p, r, _, a, h, a'⟩ := F.adapt_one ha.good
  refine (((a'.add h.base).pos S).add (h.test S (a'.meet h.base) j)).compare
    ((a'.pos S).add (h.test S h.base j)) ?_
  linear_combination (norm := abel) p.mark_union_add a r

private theorem exchange (ha : Good A) (haF : A ≤ blanket F.base) (hb : Good B)
    (j k : ℕ) :
    Near (F.test S A j + F.test S B k) (F.test S (meet A B) j + F.test S (A+B) k) := by
  obtain ⟨p, _, _, a, b, h, a', b'⟩ := F.adapt_pair ha haF hb
  refine ((h.test S a' _).add (h.test S b' _)).compare
    ((h.test S (a'.meet b') _).add (h.test S (a'.add b') _)) ?_
  linear_combination (norm := abel) -p.mark_union_add a b

private theorem reassoc (ha : Good A) (hb : Good B) (hab : A ≤ B)
    (hbF : B ≤ blanket F.base) (hc : Good C) (j k : ℕ) :
    Near ((F.test S A j + F.test S B k) + S.neg C)
      (F.test S A j + (F.test S B k + S.neg C)) := by
  obtain ⟨p, _, _, r, t, _, a', b', r', t', c'⟩ :=
    adapt_four ha hb (good_blanket _) (good_blanket _) hc hab hbF (blanket_mono F.le)
  have h : p.Shows F r t := ⟨r',t'⟩
  exact (((h.test S a' _).add (h.test S b' _)).add (c'.neg S)).compare
    ((h.test S a' _).add ((h.test S b' _).add (c'.neg S))) (add_assoc ..)

private theorem enlarge (ha : Good A) (hb : Good B) (hab : A ≤ B)
    (hbF : B ≤ blanket F.base) (j : ℕ) :
    ∃ C ≤ blanket F.base, Good C ∧ Near (F.test S A j + S.neg C) (F.test S B j) := by
  obtain ⟨C, hcB, hc, hz, hs⟩ := ha.split hb hab
  obtain ⟨_, _, _, _, _, h, a', c'⟩ := F.adapt_pair ha (hab.trans hbF) hc
  exact ⟨C, hcB.trans (add_le_blanket hbF hbF), hc,
    (h.drop S a' c' hz j).trans (F.test_similar S hs j)⟩

/-- Exchange and then enlarge the sum term, reassociating on a
second press. -/
private theorem combine (ha : Good A) (hb : Good B) (haF : A ≤ blanket F.base)
    (hbF : B ≤ blanket F.base) (hj : 0 < j) (hk : 0 < k) :
    ∃ C ≤ blanket F.base, Good C ∧
      Near (F.test S A j + F.test S B k + S.neg C) (F.test S (meet A B) (j+k)) := by
  have hab := (ha.add hb).double
  have hm := ha.meet hb
  have hmle : meet A B ≤ A+B+(A+B) := by
    have h : A ≤ A+B := fun _ _ => Body.le_add_right ..
    exact le_trans (fun _ _ => Body.meet_le_left ..) (add_le_add h h)
  have hs := add_le_blanket haF hbF
  have hle := add_le_blanket hs hs
  obtain ⟨C, hcF, hc, henl⟩ := F.enlarge S hab.right (good_blanket _) hle le_rfl k
  refine ⟨C, hcF, hc, ?_⟩
  apply ((F.exchange S ha haF hb j k).add .rfl).trans
  apply ((Near.rfl.add (F.test_similar S hab _)).add .rfl).trans
  apply (F.reassoc S hm hab.right hmle hle hc _ _).trans
  exact (Near.rfl.add (henl.trans (F.test_blanket S hk))).trans (F.test_add S hm hj k).symm

end

variable {z : Pt T} {ρ : H}

theorem Funded.blanket (hz : F.Funded S z ρ) (hj : 0 < j) :
    F.Admits S z ρ (blanket F.base) j := by
  refine ⟨good_blanket _, le_rfl, hj, ?_⟩
  rw [(F.test_blanket S hj).pr' hz.bd, pr_smul]
  exact mul_le_mul_of_nonneg_left hz.pay (Nat.cast_nonneg _)

namespace Admits

theorem mono (h : F.Admits S z ρ A j) (hz : F.Funded S z ρ) (hk : j ≤ k) :
    F.Admits S z ρ A k := by
  refine ⟨h.good, h.inside, h.pos.trans_le hk, ?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [(F.test_add S h.good h.pos l).pr' hz.bd, Nat.cast_add, add_mul]
  apply le_trans _ (pr_add ..)
  rw [pr_smul]
  exact add_le_add h.bound (mul_le_mul_of_nonneg_left hz.pay (Nat.cast_nonneg _))

theorem larger (h : F.Admits S z ρ A j) (hz : F.Funded S z ρ)
    (hab : A ≤ B) (hb : Good B) (hbF : B ≤ blanket F.base) :
    F.Admits S z ρ B j := by
  refine ⟨hb, hbF, h.pos, ?_⟩
  obtain ⟨C, hcF, hc, eqn⟩ := F.enlarge S h.good hb hab hbF j
  rw [← eqn.pr' hz.bd]
  exact (le_add_of_le_of_nonneg h.bound (hz.safe hc hcF)).trans (pr_add ..)

theorem meet (ha : F.Admits S z ρ A j) (hb : F.Admits S z ρ B k)
    (hz : F.Funded S z ρ) :
    F.Admits S z ρ (meet A B) (j+k) := by
  refine ⟨ha.good.meet hb.good, meet_le_blanket ha.inside, add_pos ha.pos hb.pos, ?_⟩
  obtain ⟨C, hcF, hc, eqn⟩ := F.combine S ha.good hb.good ha.inside hb.inside ha.pos hb.pos
  rw [← eqn.pr' hz.bd, Nat.cast_add, add_mul]
  apply le_trans _ (pr_add ..)
  exact le_add_of_le_of_nonneg ((add_le_add ha.bound hb.bound).trans (pr_add ..)) (hz.safe hc hcF)

theorem similar (h : F.Admits S z ρ A j) (hz : Bd z) (hs : Similar A B)
    (hb : B ≤ blanket F.base) : F.Admits S z ρ B j := by
  refine ⟨hs.right, hb, h.pos, ?_⟩
  rw [← (F.test_similar S hs _).pr' hz]
  exact h.bound

theorem inf (ha : F.Admits S z ρ A j) (hb : F.Admits S z ρ B k)
    (hz : F.Funded S z ρ) (sa : Soft A) (sb : Soft B) :
    F.Admits S z ρ (A ⊓ B) (j+k) :=
  (ha.meet hb hz).similar hz.bd (sa.similar_inf sb) (inf_le_left.trans ha.inside)

end Admits

/-! Functoriality for sheets. -/

end Fee

namespace Sheet

variable {J : Tags} {D : Sheet T P.paper J} {f : Route I J}

theorem Finer.flag (h : S.Finer D f) (R : Kernel P) :
    Near (D.flag R) (S.flag R) := h.pos _

theorem Finer.due (h : S.Finer D f) (F : Fee P) :
    Near (F.due D) (F.due S) := (h.flag _).add ((h.flag _).smul _)

theorem Finer.extra (h : S.Finer D f) (F : Fee P) (j : ℕ) :
    Near (F.extra D j) (F.extra S j) :=
  ((h.flag _).smul _).add ((h.flag _).smul _)

theorem Finer.test (h : S.Finer D f) (F : Fee P) (A : Pack P J) (j : ℕ) :
    Near (F.test D A j) (F.test S (along f A) j) :=
  (h.pos _).add (h.extra F j)

variable {g : Beam T V} {S' : Sheet V P.paper I}

theorem Copies.flag (h : S.Copies g S') (R : Kernel P) :
    Near (g (S.flag R)) (S'.flag R) := h.pos _

theorem Copies.due (h : S.Copies g S') (F : Fee P) :
    Near (g (F.due S)) (F.due S') := by
  obtain ⟨_, _, _, _, e, _⟩ := F.adapt_one (good_blanket (I := I) F.base)
  exact (e.due S).copy (e.due S') h

theorem Copies.test (h : S.Copies g S') (F : Fee P) (ha : Good A) (j : ℕ) :
    Near (g (F.test S A j)) (F.test S' A j) := by
  obtain ⟨_, _, _, _, e, a⟩ := F.adapt_one ha
  exact (e.test S a j).copy (e.test S' a j) h

end Sheet

namespace Fee

variable {z : Pt T} {ρ : H} {J : Tags} {D : Sheet T P.paper J} {f : Route I J}

theorem Funded.coarser (hz : F.Funded S z ρ) (h : S.Finer D f) : F.Funded D z ρ where
  bd := hz.bd
  pay := by rw [(h.due F).pr' hz.bd]; exact hz.pay
  safe {A} ha hle := by
    rw [(h.neg A).pr' hz.bd]
    exact hz.safe (ha.along f) (fun n i => hle n (f n i))

theorem Admits.finer {A : Pack P J} (ha : F.Admits D z ρ A j) (hz : Bd z)
    (h : S.Finer D f) : F.Admits S z ρ (along f A) j where
  good := ha.good.along f
  inside n i := ha.inside n (f n i)
  pos := ha.pos
  bound := by rw [← (h.test F A j).pr' hz]; exact ha.bound

theorem Admits.coarser {A : Pack P J} (ha : F.Admits S z ρ (along f A) j)
    (hz : Bd z) (h : S.Finer D f) (hgood : Good A) (hle : A ≤ blanket F.base) :
    F.Admits D z ρ A j := by
  refine ⟨hgood, hle, ha.pos, ?_⟩
  rw [(h.test F A j).pr' hz]; exact ha.bound

variable {g : Beam T V} {S' : Sheet V P.paper I}

theorem Funded.copy (hz : F.Funded S z ρ) (h : S.Copies g S') :
    F.Funded S' (g z) ρ where
  bd := hz.bd.map _
  pay := hz.pay.trans (g.gain_to hz.bd (h.due F))
  safe ha hle := (hz.safe ha hle).trans (g.gain_to hz.bd (h.neg _))

theorem Admits.copy (ha : F.Admits S z ρ A j) (hz : Bd z) (h : S.Copies g S') :
    F.Admits S' (g z) ρ A j :=
  ⟨ha.good, ha.inside, ha.pos,
    ha.bound.trans (g.gain_to hz (h.test F ha.good j))⟩

end Fee

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
