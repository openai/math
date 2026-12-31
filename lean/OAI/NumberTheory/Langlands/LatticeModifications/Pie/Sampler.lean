module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pie.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Tally

/-!
# Reading a joint signature

A sampler (one lane) reads marks across fixed cuts, here using just
lengths (not masses). The score by insertion temperatures will use
positive combinations of prefix sums of dimensions from the signature.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pie

open Hasse MeterTree

structure Sampler (A : Type) where
  Cut : Type
  [finite : Fintype Cut]
  mark : Cut → A
  length : Cut → ℝ

attribute [instance] Sampler.finite

namespace Sampler

variable {A : Type} (R : Sampler A)

/-- Sensing a quantity by integrating over cuts. -/
def sense (f : A → ℝ) : ℝ :=
  ∑ w, R.length w * f (R.mark w)

abbrev Beat (b n : ℕ) := List.Vector (Option (Fin (2*b))) n × Fin (2*b)

variable {b : ℕ} {d : A → ℕ}
    (s : (x : A) → Sig b (d x))

def note (n : ℕ) (j : Beat b n) (x : A) : ℝ :=
  (s x).score (lineage j.1.val) j.2.succ

def pitch (n) (j : Beat b n) : ℝ :=
  R.sense (note s n j)

def trial (g : Gear b) (n : ℕ) : ℝ :=
  R.sense (fun x => g.trial (Tape.read (s x)) n)

def score (g : Gear b) (r : Lever) (q : ℝ) : ℝ :=
  R.sense (fun x => g.score r q (Tape.read (s x)))

lemma hasSum (g : Gear b) (r : Lever) {q : ℝ} (hq : 2*(2*b+1) ≤ q) :
    HasSum (fun n => r.power q n * R.trial s g n) (R.score s g r q) := by
  simp only [trial, score, sense, Finset.mul_sum]
  refine hasSum_sum fun w _ => ?_
  simp_rw [mul_left_comm _ (R.length w)]
  refine (g.hasSum r hq (Nat.cast_nonneg (d (R.mark w))) ?_).mul_left _
  intro w j
  exact_mod_cast (s _).bound _

lemma trial_eq (g) (n) :
    R.trial s g n = ∑ j : Beat b n, g.weight j.1.val j.2 * R.pitch s n j := by
  simp only [trial, sense, pitch, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Gear.trial, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [note, Sig.score, Tape.read, Gear.pitch,
    Nat.cast_sum]

  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun j : Fin (2*b) => Finset.univ.filter (fun i => i.val < j.succ.val))]
  · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    ring
  · simp


structure Resolves {I : Type} (S : I → Sampler A) : Prop where
  nonneg (i w) : 0 ≤ (S i).length w
  zero (f : A → ℝ) : (∀ i, (S i).sense f = 0) → f = 0

lemma Resolves.ext {I : Type} {S : I → Sampler A} (h : Resolves S)
    {f g : A → ℝ} (e : ∀ i, (S i).sense f = (S i).sense g) : f = g :=
  sub_eq_zero.mp <| h.zero _ fun i => by
    simpa [sense, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using e i

variable {s} {t : (x : A) → Sig b (d x)} {n : ℕ}

lemma length_lineage (j : Beat b n) : (lineage j.1.val).length ≤ n :=
  (lineage_length _).trans_eq j.1.property

lemma note_mono (h : s ≤ t) (e : ∀ x, (s x).Agree (t x) n) (j) :
    note s n j ≤ note t n j :=
  fun x => Nat.cast_le.mpr (h x _ ((e x).weaken (length_lineage j)) _)

lemma note_eq (e : ∀ x, (s x).Agree (t x) (n+1)) (j) : note s n j = note t n j :=
  funext fun x => congrArg _ <| Sig.agree_succ.mp (e x) _ (length_lineage j) _

lemma succ (e : ∀ x, (s x).Agree (t x) n)
    (eq : ∀ j, note s n j = note t n j) (x) :
    (s x).Agree (t x) (n+1) := by
  rw [Sig.agree_succ]
  intro w hw
  rcases hw.eq_or_lt with hw|hw
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      have := congrFun (eq (⟨w.map some, by simp [hw]⟩, j)) x
      simpa [note] using this
  · exact Sig.agree_succ.mp ((e x).weaken hw) w le_rfl

lemma trial_eq_of_agree (g) (e : ∀ x, (s x).Agree (t x) (n+1)) :
    R.trial s g n = R.trial t g n := by
  simp only [trial_eq, pitch, note_eq e]

lemma trial_mono (nn : ∀ w, 0 ≤ R.length w) (g) (h : s ≤ t)
    (e : ∀ x, (s x).Agree (t x) n) : R.trial s g n ≤ R.trial t g n := by
  simp only [trial_eq, pitch, sense]
  refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans (g.one ..)))
  exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (note_mono h e j _) (nn w)

end Sampler
end OAI.NumberTheory.Langlands.LatticeModifications.Pie
