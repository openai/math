module

public import OAI.NumberTheory.Langlands.Exhibit
public import OAI.NumberTheory.Langlands.Panel.Session.SessionEval
public import OAI.Geometry.Langlands.Frame
import OAI.NumberTheory.Langlands.Indep
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ConeSumMap
import Mathlib.Tactic.Linarith

/-!
# Using a register in the macroscopic session

A register creates a positive and negative full flag. A reading on it
produces two endpoints (positive, negative), splitting up the energy of
the full flag. These endpoints are used for low and high frame support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Opposite full flags and a pair of endpoints. `F` is full, `N` its
negative, `L` a positive reading, `J` the omission for the same reading. -/
structure FlagEnds {X : Type*} [MetricSpace X] [Zero X] (F N L J : X) : Prop where
  opp : ConeOpposite F N
  add : coneAdd F J = L
  sub : coneAdd N L = J
  orth : pairing L J = 0

namespace FlagEnds

open Geometry.Langlands

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] {F N L J : X}

theorem symm (h : FlagEnds F N L J) : FlagEnds N F J L :=
  ⟨h.opp.symm, h.sub, h.add, by rw [pairing_comm, h.orth]⟩

theorem pair_LN (h : FlagEnds F N L J) :
    pairing L N = -pairing L L := by
  have o := h.orth
  rw [← h.sub, pairing_comm, coneAdd_comm, pairing_coneAdd_left] at o
  linarith [pairing_comm N L]

theorem budget (h : FlagEnds F N L J) :
    pairing F F = pairing L L + pairing J J := by
  rw [← h.add, pairing_coneAdd_self]
  linarith [h.symm.pair_LN, pairing_comm F J]

theorem pair_LF (h : FlagEnds F N L J) :
    pairing L F = pairing L L := by
  nth_rw 1 [← h.add]
  rw [pairing_coneAdd_left]
  linarith [h.budget, h.symm.pair_LN, pairing_comm F J]

theorem parallel (h : FlagEnds F N L J) : ConeParallel F N L :=
  ⟨h.opp, by rw [h.pair_LF, h.pair_LN, add_neg_cancel]⟩

theorem bound [CompleteSpace X] {ι : Type*} [Fintype ι] (h : FlagEnds F N L J)
    {x : ι → X} (s : FrameSupport x L)
    (hp : ∀ i, ConeParallel F N (x i)) :
    FrameBound (frameSum x) N (pairing L L) :=
  s.bound_parallel le_rfl (fun i => (hp i).symm) h.pair_LF.ge

theorem recovery (h : FlagEnds F N L J) {C D : X}
    (hc : FrameBound C N (pairing L L)) (hd : FrameBound D F (pairing J J))
    (cross : 0 ≤ pairing C D) :
    FrameRecovery C D F N (pairing L L) (pairing J J) :=
  ⟨h.opp, h.budget, hc, hd, cross⟩

theorem bridge (h : FlagEnds F N L J) {C D : X}
    (hr : FrameRecovery C D F N (pairing L L) (pairing J J))
    (ho : ConeOpposite D J) :
    ConeOpposite C L :=
  hr.bridge ho h.symm.orth.ge (by rw [pairing_comm F, h.pair_LF]) le_rfl

end FlagEnds

namespace Panel.Session

open _root_.Filter Topology

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type}

structure Register (S : Session U Ω) (A : τ → Type) where
  e : ∀ i, Exhibit (A i) (Ω i)
  bounded : ∃ b, ∀ᶠ i in U.f, (S.P i).rate * Real.log (Nat.card (A i)) ≤ b

namespace Register

variable {S : Session U Ω} {A D ι : τ → Type} (r : Register S A)

/-- Restrict further. -/
def sub [∀ i, Finite (A i)] [∀ i, Nonempty (D i)]
    (e : ∀ i, Exhibit (D i) (A i)) : Register S D where
  e i := (r.e i).comp (e i)
  bounded := by
    obtain ⟨b, hb⟩ := r.bounded
    refine ⟨b, hb.mono fun i hi => ?_⟩
    let : Finite (D i) := Finite.of_surjective (fun x => ((e i).code x).1)
      (Prod.fst_surjective.comp (e i).code.surjective)
    apply le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr (Nat.card_pos (α := D i))) ?_)
      (S.P i).rate_nonneg) hi
    exact_mod_cast Nat.card_le_card_of_surjective _
      (Prod.fst_surjective.comp (e i).code.surjective)

/-- Relabel the register. -/
def relabel (e : ∀ i, A i ≃ D i) : Register S D where
  e i := (r.e i).relabel (e i)
  bounded := by
    obtain ⟨b, hb⟩ := r.bounded
    refine ⟨b, hb.mono fun i hi => ?_⟩
    rwa [← Nat.card_congr (e i)]

def full : S.Flag := S.book fun i => (r.e i).full

def neg : S.Flag := S.book fun i => (r.e i).neg

variable [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
  [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]

def left (r : Register S (fun i => A i × D i)) : Register S A :=
  r.sub fun i => ⟨D i, Equiv.refl _⟩

def right (r : Register S (fun i => A i × D i)) : Register S D :=
  r.sub fun i => ⟨A i, Equiv.prodComm ..⟩

@[simp] theorem e_left (r : Register S (fun i => A i × D i)) (i) :
    r.left.e i = (r.e i).left := rfl

@[simp] theorem e_right (r : Register S (fun i => A i × D i)) (i) :
    r.right.e i = (r.e i).right := rfl

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem calm_point {x : ∀ i, ι i → Reading (A i)} :
    S.Calm (fun i j => (r.e i).put (x i j).point) := by
  obtain ⟨b, hb⟩ := r.bounded
  apply Calm.of_energy
  refine hb.mono fun i hi j => le_trans ?_ hi
  refine mul_le_mul_of_nonneg_left ?_ (S.P i).rate_nonneg
  rw [Exhibit.energy_put, Reading.energy_point]
  exact sub_nonneg.mp (by rw [← Reading.energy_negPoint]; exact BookPoint.energy_nonneg _)

theorem calm_negPoint {x : ∀ i, ι i → Reading (A i)} :
    S.Calm (fun i j => (r.e i).put (x i j).negPoint) := by
  obtain ⟨b, hb⟩ := r.bounded
  apply Calm.of_energy
  refine hb.mono fun i hi j => le_trans ?_ hi
  rw [Exhibit.energy_put, Reading.energy_negPoint]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Partn.mass_nonneg _)) (S.P i).rate_nonneg

theorem mild_point {x : ∀ i, Reading (A i)} :
    S.Mild (fun i => (r.e i).put (x i).point) :=
  (r.calm_point (x := fun i (_ : Unit) => x i)).mild fun _ => ()

theorem mild_negPoint {x : ∀ i, Reading (A i)} :
    S.Mild (fun i => (r.e i).put (x i).negPoint) :=
  (r.calm_negPoint (x := fun i (_ : Unit) => x i)).mild fun _ => ()

theorem mild_full : S.Mild (fun i => (r.e i).full) := by
  simpa [Exhibit.full] using r.mild_point (x := fun _ => ⊤)

theorem mild_neg : S.Mild (fun i => (r.e i).neg) := by
  simpa [Exhibit.neg] using r.mild_negPoint (x := fun _ => ⊥)

variable [API]

theorem opp : ConeOpposite r.full r.neg :=
  S.book_opp r.mild_full r.mild_neg (.of_forall fun i a => ((S.P i).book a).put_opp _)

theorem ends (L : ∀ i, Reading (A i)) :
    FlagEnds r.full r.neg (S.book (fun i => (r.e i).put (L i).point))
      (S.book (fun i => (r.e i).put (L i).negPoint)) where
  opp := r.opp
  add := by
    refine S.book_add r.mild_full r.mild_negPoint r.mild_point (.of_forall fun i a => ?_)
    rw [coneAdd_comm]
    exact (((S.P i).book a).onFactor (r.e i)).neg_add_full _
  sub := by
    refine S.book_add r.mild_neg r.mild_point r.mild_negPoint (.of_forall fun i a => ?_)
    rw [coneAdd_comm]
    exact (((S.P i).book a).onFactor (r.e i)).map_shift _ _ |>.symm
  orth := by
    rw [pairing_comm, ← mul_zero S.mass]
    refine S.book_pair_eq r.mild_negPoint r.mild_point tendsto_const_nhds
      (.of_forall fun i a => ?_)
    rw [mul_zero]
    exact (((S.P i).book a).onFactor (r.e i)).pairing_neg_of_le le_rfl

theorem eval_parallel [∀ i, Finite (ι i)]
    {L : S.Layouts ι} {x : ∀ i, ι i → BookPoint (A i)}
    (h : S.Clean L) (hx : S.Calm (fun i j => (r.e i).put (x i j))) :
    ConeParallel r.full r.neg (S.eval L (fun i j => (r.e i).put (x i j))) := by
  rw [full, neg, ← S.spec.eval_book h r.mild_full, ← S.spec.eval_book h r.mild_neg]
  exact S.eval_parallel h r.mild_full.calm r.mild_neg.calm hx (.of_forall
    fun i _ a => ((S.P i).book a).put_parallel _ _)

theorem add_full (r : Register S (fun i => A i × D i)) :
    coneAdd r.left.full r.right.full = r.full :=
  S.book_add r.left.mild_full r.right.mild_full r.mild_full (.of_forall
    fun i a => ((S.P i).book a).put_add_full _)

theorem add_neg (r : Register S (fun i => A i × D i)) :
    coneAdd r.left.neg r.right.neg = r.neg :=
  S.book_add r.left.mild_neg r.right.mild_neg r.mild_neg (.of_forall
    fun i a => ((S.P i).book a).put_add_neg _)

theorem pairing_left_right [∀ i, Finite (ι i)]
    (r : Register S (fun i => A i × D i))
    {L : S.Layouts ι} {x : ∀ i, ι i → BookPoint (A i)} {y : ∀ i, ι i → BookPoint (D i)}
    (h : S.Clean L) (hx : S.Calm (fun i j => (r.left.e i).put (x i j)))
    (hy : S.Calm (fun i j => (r.right.e i).put (y i j))) :
    pairing (S.eval L (fun i j => (r.left.e i).put (x i j)))
      (S.eval L (fun i j => (r.right.e i).put (y i j))) = 0 := by
  rw [← mul_zero S.mass]
  refine S.eval_pair_eq h hx hy tendsto_const_nhds (.of_forall fun i _ a => ?_)
  rw [mul_zero]
  exact ((S.P i).book a).pairing_put_left_right _ _ _

theorem energy_point [Panel.BookAPI] {x : ∀ i, Reading (A i)} {m : ℝ}
    (h : Tendsto (fun i => (S.P i).rate * (x i).part.mass) U.f (𝓝 m)) :
    let z := S.book (fun i => (r.e i).put (x i).point)
    pairing z z = S.mass * m := by
  apply S.book_energy
  simpa using h

end Register
end Panel.Session
end OAI.NumberTheory.Langlands
