module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pie.Sampler
import Mathlib.Topology.Algebra.Order.Field

/-!
# Assigning insertion temperature profiles

At each depth slightly perturb all gear weights to obtain trial
scores separating all signatures first differing there. Set
temperatures with successive steep drops, from the end of
the finite distinguishing segment backwards; so that the full
integrated score still gives an injective extension of the
specialization order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pie

open Sampler Hasse Filter Topology

structure Code (I : Type) (b : ℕ) where
  gear : I → Gear b
  lever : Lever

namespace Code

variable {A I : Type} [Fintype I] {b : ℕ}
    (c : Code I b) (S : I → Sampler A) {d : A → ℕ}

abbrev Label (d : A → ℕ) (b : ℕ) := (x : A) → Sig b (d x)

def trial (s : Label d b) (n : ℕ) :=
  ∑ i, (S i).trial s (c.gear i) n

def score (q : ℝ) (s : Label d b) :=
  ∑ i, (S i).score s (c.gear i) c.lever q

structure Good (q : ℝ) (d : A → ℕ) : Prop where
  inj : Function.Injective (c.score S q (d := d))
  mono : Monotone (c.score S q (d := d))
  tap {s t : Label d b} :
    s ≤ t → ¬ (∀ x, (s x).Agree (t x) 1) →
    ∃ i, (S i).trial s (c.gear i) 0 < (S i).trial t (c.gear i) 0

private lemma weights {J P : Type} [Fintype J] (f : P → J → ℝ) (u : Finset P) :
    ∃ r : J → ℝ, (∀ j, 1 < r j ∧ r j < 2) ∧
      ∀ x ∈ u, f x ≠ 0 → ∑ j, r j * f x j ≠ 0 := by
  classical
  induction u using Finset.induction with
  | empty => exact ⟨fun _ => 1.5, by norm_num, by simp⟩
  | @insert x u _ ih =>
    obtain ⟨r, hr, h⟩ := ih
    by_cases hx : f x ≠ 0 → ∑ j, r j * f x j ≠ 0
    · exact ⟨r, hr, (Finset.forall_mem_insert ..).mpr ⟨hx,h⟩⟩
    push Not at hx
    obtain ⟨j,hj⟩ : ∃ j, f x j ≠ 0 := by
      by_contra! e; exact hx.1 (funext e)
    let w (t : ℝ) (k : J) := r k + if k = j then t else 0
    have e t y : ∑ k, w t k * f y k = (∑ k, r k * f y k) + t * f y j := by
      simp [w, add_mul, Finset.sum_add_distrib, ite_mul]
    have ok : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y : ↥u,
        f y ≠ 0 → ∑ k, w t k * f y k ≠ 0 := by
      refine eventually_all.mpr fun y => ?_
      by_cases hy : f y = 0
      · simp [hy]
      simp only [Ne, hy, not_false_eq_true, forall_const, e]
      exact (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually_ne
        (by simpa using h y y.2 hy)
    obtain ⟨t,h,ht⟩ := ((ok.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (sub_pos.mpr (hr j).2))).exists
    refine ⟨w t, fun k => ?_, (Finset.forall_mem_insert ..).mpr
      ⟨fun _ => ?_, fun y hy => h ⟨y,hy⟩⟩⟩
    · rcases eq_or_ne k j with rfl|hne
      · simp only [w, ↓reduceIte]
        exact ⟨((hr _).1.trans (lt_add_of_pos_right _ ht.1)), lt_sub_iff_add_lt'.mp ht.2⟩
      · simpa [w, hne] using hr k
    · rw [e, hx.2, zero_add]
      exact mul_ne_zero ht.1.ne' hj


private def Sharp (d : A → ℕ) : Prop :=
  ∀ (s t : Label d b) n, (∀ x, (s x).Agree (t x) n) →
    c.trial S s n = c.trial S t n → ∀ x, (s x).Agree (t x) (n+1)

private lemma sharp_exists [Finite A] (hS : Resolves S) (b : ℕ) (d : A → ℕ) :
    ∃ c : Code I b, c.Sharp S d := by
  let := Fintype.ofFinite (Label d b)
  let f n (p : Label d b × Label d b) (ij : I × Beat b n) :=
    (S ij.1).pitch p.1 n ij.2 - (S ij.1).pitch p.2 n ij.2
  choose r hr e using fun n => weights (f n) Finset.univ
  let g (i : I) : Gear b := {
    weight := fun w j => r w.length (i, ⟨w,rfl⟩, j)
    one := fun _ _ => (hr _ _).1.le
    two := fun _ _ => (hr _ _).2.le }
  have rwgt (n i) (j : Beat b n) :
      (g i).weight j.1.val j.2 = r n (i,j) := by rcases j with ⟨⟨w,rfl⟩,j⟩; rfl
  refine ⟨⟨g, ⟨fun _ => 1, fun _ => le_rfl, antitone_const⟩⟩, ?_⟩
  intro s t n est hst
  have eq : f n (s,t) = 0 := by
    apply of_not_not
    intro ne
    apply e n (s,t) (Finset.mem_univ _) ne
    rw [Fintype.sum_prod_type]
    simpa only [trial, trial_eq, rwgt, f, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hst
  exact Sampler.succ est (fun j => hS.ext fun i => sub_eq_zero.mp (congrFun eq (i,j)))

lemma hasSum {q : ℝ} (hq : 2*(2*b+1) ≤ q) (s : Label d b) :
    HasSum (fun n => c.lever.power q n * c.trial S s n) (c.score S q s) := by
  simp only [trial, score, Finset.mul_sum]
  exact hasSum_sum fun i _ => (S i).hasSum s _ _ hq

private def bump (n : ℕ) (R : ℝ) : Code I b :=
  ⟨c.gear, {
    rise := fun m => c.lever.rise m + if m ≤ n then max R 0 else 0
    one := fun m => (c.lever.one m).trans (le_add_of_nonneg_right (by split <;> simp))
    anti := by
      intro i j h
      exact add_le_add (c.lever.anti h) (by
        by_cases hj : j ≤ n
        · simp [hj, h.trans hj]
        · rw [ite_eq_right hj]; split <;> simp)
  }⟩

variable {q : ℝ} (hq : 2*(2*b+1) ≤ q)
include hq


private lemma bump_score {s t : Label d b} {n R}
    (e : ∀ x, (s x).Agree (t x) n) :
    (c.bump n R).score S q t - (c.bump n R).score S q s =
      (c.score S q t - c.score S q s) +
        max R 0 * (q⁻¹^n * (c.trial S t n - c.trial S s n)) := by
  rw [← sub_eq_iff_eq_add']
  refine ((((c.bump n R).hasSum S hq t).sub ((c.bump n R).hasSum S hq s)).sub
    ((c.hasSum S hq t).sub (c.hasSum S hq s))).unique ?_
  have rwtrial v m : (c.bump n R).trial S (d := d) v m = c.trial S v m := rfl
  simp only [rwtrial]
  simp only [Lever.power, bump]
  convert! hasSum_ite_eq n (max R 0 * (q⁻¹^n * (c.trial S t n - c.trial S s n))) using 1
  funext m
  rcases lt_trichotomy m n with h|rfl|h
  · have eh : c.trial S s m = c.trial S t m :=
      Finset.sum_congr rfl fun i _ => (S i).trial_eq_of_agree _ (fun x => (e x).weaken h)
    simp [eh, h.ne]
  · simp; ring
  · simp [not_le.mpr h, h.ne']


private def Sorted (d : A → ℕ) (q : ℝ) (n : ℕ) : Prop :=
  ∀ (s t : Label d b), (∀ x, (s x).Agree (t x) n) →
    ((c.score S q s = c.score S q t → s = t) ∧
     (s ≤ t → c.score S q s ≤ c.score S q t))

variable [Finite A]

private lemma better (hS : Resolves S) {n} (hs : c.Sharp S d)
    (h : c.Sorted S d q (n+1)) :
    ∃ c' : Code I b, c'.Sharp S d ∧ c'.Sorted S d q n := by
  have mq : 0 < q := lt_of_lt_of_le (by positivity) hq
  have sort : ∀ᶠ R in (atTop : Filter ℝ), ∀ (s t : Label d b),
      (∀ x, (s x).Agree (t x) n) → c.trial S s n < c.trial S t n →
        (c.bump n R).score S q s < (c.bump n R).score S q t := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
    filter_upwards [eventually_gt_atTop
      ((c.score S q s - c.score S q t) / (q⁻¹^n * (c.trial S t n - c.trial S s n)))]
      with R hR e lt
    rw [← sub_pos, c.bump_score S hq e]
    have := (div_lt_iff₀ (mul_pos (by positivity : 0 < q⁻¹^n)
      (sub_pos.mpr lt))).mp (hR.trans_le (le_max_left R 0))
    linarith
  obtain ⟨R,hR⟩ := sort.exists
  refine ⟨c.bump n R, hs, fun s t e => ?_⟩
  rcases lt_trichotomy (c.trial S s n) (c.trial S t n) with lt|eq|gt
  · have l := hR s t e lt
    exact ⟨fun he => (l.ne he).elim, fun _ => l.le⟩
  · obtain ⟨inj,mono⟩ := h s t (hs s t n e eq)
    have st := c.bump_score S hq (R := R) e
    rw [eq, sub_self, mul_zero, mul_zero, add_zero] at st
    exact ⟨fun he => inj (by linarith), fun le => by linarith [mono le]⟩
  · have l := hR t s (fun x => (e x).symm) gt
    refine ⟨fun he => (l.ne he.symm).elim, fun le => (gt.not_ge ?_).elim⟩
    exact Finset.sum_le_sum fun i _ => (S i).trial_mono (hS.nonneg i) _ le e

theorem exists_good (hS : Resolves S) (d : A → ℕ) :
    ∃ c : Code I b, c.Good S q d := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun x => d x + 1).bddAbove
  obtain ⟨c,hs,h⟩ : ∃ c : Code I b, c.Sharp S d ∧ c.Sorted S d q 0 := by
    refine Nat.decreasingInduction
      (motive := fun n _ => ∃ c : Code I b, c.Sharp S d ∧ c.Sorted S d q n)
      (fun _ _ ⟨c,hs,h⟩ => c.better S hq hS hs h) ?_ (Nat.zero_le N)
    obtain ⟨c,hs⟩ := sharp_exists S hS b d
    refine ⟨c,hs,fun s t e => ?_⟩
    have : s = t := funext fun x =>
      (s x).eq_of_agree (t x) ((e x).weaken (hN ⟨x,rfl⟩))
    rw [this]
    exact ⟨fun _ => rfl, fun _ => le_rfl⟩
  have z (s t : Label d b) (x) := Sig.agree_zero (s x) (t x)
  refine ⟨c, ⟨fun {s t} => (h s t (z s t)).1, fun {s t} => (h s t (z s t)).2, ?_⟩⟩
  intro s t le ne
  by_contra! hh
  refine ne (hs s t 0 (z s t) ?_)
  exact Finset.sum_congr rfl (fun i _ => le_antisymm
    ((S i).trial_mono (hS.nonneg i) _ le (z s t)) (hh i))

end Code
end OAI.NumberTheory.Langlands.LatticeModifications.Pie
