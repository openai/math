module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon.Shard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.Apart.TintCRT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintPlace
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Rolling in shards for a prime window
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open scoped NNReal Topology
open Tint

variable {B : Base} [B.Valid] [Base.BallotAPI]
  {T : Tower B} (b : T.Beacon)

variable (z : ℝ) (w : Finset Nat.Primes) (f g : Profile T.K)

def roll (t : ℝ) := ∑ p ∈ w, b.ink z p f t

theorem roll_mono : Monotone (b.roll z w f) := fun _ _ h =>
  Finset.sum_le_sum fun _ _ => b.ink_mono _ _ _ h

theorem roll_zero : b.roll z w f 0 = 0 := by simp [roll,ink_zero]

theorem roll_add_time (s t) : b.roll z w f (s+t) = b.roll z w f s + b.roll z w f t := by
  simp only [roll,ink_add_time,Finset.sum_add_distrib]

theorem roll_add (t) : b.roll z w (f+g) t = b.roll z w f t + b.roll z w g t := by
  simp only [roll,ink_add,Finset.sum_add_distrib]

theorem roll_smul (c : ℝ≥0) (t : ℝ) :
    b.roll z w (c • f) t = b.roll z w f (c*t) := by
  simp only [roll,ink_smul]

theorem roll_nonpos {t} (ht : t ≤ 0) : b.roll z w f t ≤ 0 :=
  (b.roll_mono _ _ _ ht).trans_eq (b.roll_zero ..)

variable {s t z z' : ℝ} {p q : Nat.Primes}
    {w w' : Finset Nat.Primes} {f g : Profile T.K}

theorem ink_apart_of_ne (hs : s ≤ 0) (ht : t ≤ 0) (hne : p ≠ q) :
    Apart (b.ink z p f s) (b.ink z' q g t) := by
  obtain ⟨c,hc,hp⟩ := b.path_le_ink z p f s
  obtain ⟨d,hd,hq⟩ := b.path_le_ink z' q g t
  have h := (coprime_iff ..).mp (B.coprime_prime hne.symm) d c hd hc
  exact ((h.of_le hp (b.ink_nonpos _ _ _ hs)).symm.of_le hq (b.ink_nonpos _ _ _ ht))

private theorem combine (hs : s ≤ 0) (ht : t ≤ 0)
    (h : ∀ p ∈ w, ∀ q ∈ w', Apart (b.ink z p f s) (b.ink z' q g t)) :
    Apart (b.roll z w f s) (b.roll z' w' g t) :=
  (Apart.sum_right (b.roll_nonpos _ _ _ ht) _ _ fun p hp =>
    (Apart.sum_right (b.ink_nonpos _ _ _ hs) _ _ (h p hp)).symm).symm

theorem roll_apart_of_disjoint (hs : s ≤ 0) (ht : t ≤ 0) (hd : Disjoint w w') :
    Apart (b.roll z w f s) (b.roll z' w' g t) :=
  b.combine hs ht fun _ hp _ hq => b.ink_apart_of_ne hs ht
    (fun e => Finset.disjoint_left.mp hd hp (e ▸ hq))

theorem roll_apart (ht : t ≤ 0) (h : f ⊓ g = 0) :
    Apart (b.roll z w f t) (b.roll z w g t) := by
  refine b.combine ht ht fun p _ q _ => ?_
  obtain rfl|hne := eq_or_ne p q
  · exact b.ink_apart z p f g ht h
  exact b.ink_apart_of_ne ht ht hne

omit [Base.BallotAPI] in
private theorem shiftLub {R : Arith} {a b c d : R.UnitForm} (h : Apart a b)
    (e : c + d = 0) : IsLUB {a+c,b+c} c := by
  refine ⟨?_,fun x hx => ?_⟩
  · rintro _ (rfl|rfl)
    · exact add_le_of_nonpos_left h.left
    exact add_le_of_nonpos_left h.right
  have k : 0 ≤ x + d := h.2 fun y hy => by
    have : y+c ≤ x := hx (by rcases hy with (rfl|rfl) <;> simp)
    simpa only [add_assoc,e,add_zero] using add_le_add_left this d
  have := add_le_add_left k c
  rwa [zero_add,add_assoc,add_comm d,e,add_zero] at this

theorem roll_lub (ht : t ≤ 0) :
    IsLUB {b.roll z w f t,b.roll z w g t} (b.roll z w (f ⊓ g) t) := by
  let m := f ⊓ g
  have hd : (f - m) ⊓ (g - m) = 0 := by
    ext x
    simp only [Profile.inf_apply,Profile.sub_apply,m,Profile.zero_apply]
    rcases le_total (f x) (g x) with h|h
    · rw [inf_eq_left.mpr h,sub_self,sup_idem,inf_eq_left.mpr le_sup_right]
    rw [inf_eq_right.mpr h,sub_self,sup_idem,inf_eq_right.mpr le_sup_right]
  have k : b.roll z w m t + b.roll z w m (-t) = 0 := by
    rw [← b.roll_add_time,add_neg_cancel,b.roll_zero]
  have h := shiftLub (b.roll_apart (z:=z) (w:=w) ht hd) k
  rwa [← roll_add, ← roll_add, tsub_add_cancel_of_le inf_le_left,
    tsub_add_cancel_of_le inf_le_right] at h

omit [Base.BallotAPI] in
private theorem deg_sum {R : Arith} (a : Nat.Primes → R.UnitForm) :
    (∑ p ∈ w, a p).deg = ∑ p ∈ w, (a p).deg := by
  let e : R.UnitForm →+ ℝ :=
    ⟨⟨Form.deg,(Bundle.deg_form _).trans R.deg_unit⟩,fun x y => by
      change (x +ᵥ y).deg = _
      rw [Form.deg_vadd_unit,R.rank_unit,mul_one,add_comm]⟩
  exact map_sum e _ _

theorem tendsto_deg_roll {I : Type} {l : Filter I} (r : Reel l) (hf : Continuous f)
    (t : ℝ) :
    Tendsto (fun i => (b.roll (r.center i) (r.window i) f t).deg) l (𝓝 (f.mass * t)) := by
  simp only [roll,deg_sum,deg_ink,← Finset.mul_sum]
  rw [mul_comm f.mass]
  exact (b.mean r hf).const_mul t

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon
