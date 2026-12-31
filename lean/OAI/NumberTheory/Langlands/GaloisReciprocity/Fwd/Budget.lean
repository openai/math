module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Layer budget and flat intervals

Pure selection lemmas for finding sectors.

On an abstract ranked order `A` with ruler `r`, think of a random layer
of a chain from bottom to top, with weight its width. The budget for an
observable on **all** possible layers is a number bounding its mean,
proved by telescoping (no chain chosen yet).

To finitely many tests (functions on A with slopes bounded in [0,1]),
we can completely flatten a layer: no substep carries a significant
excess. And at the same time we can get the observable not much above
budget.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open scoped Classical

structure Layer (A : Type*) [PartialOrder A] where
  lo : A
  hi : A
  lt : lo < hi

structure Ruler (A : Type*) [PartialOrder A] [BoundedOrder A] where
  cut : A → ℝ
  strict : StrictMono cut
  bot : cut ⊥ = 0
  top : cut ⊤ = 1

namespace Ruler

variable {A : Type*} [PartialOrder A] [BoundedOrder A] (r : Ruler A)

def width (L : Layer A) := r.cut L.hi - r.cut L.lo

def slope (f : A → ℝ) (L : Layer A) := (f L.hi - f L.lo) / r.width L

def Test (f : A → ℝ) : Prop := ∀ L, r.slope f L ∈ Icc (0:ℝ) 1

def Budget (g : Layer A → ℝ) (b : ℝ) : Prop :=
  ∃ f : A → ℝ, (∀ L, g L ≤ r.slope f L) ∧ f ⊤ - f ⊥ ≤ b

/-- Exception budget for a condition on layers. -/
def Most (p : Layer A → Prop) := r.Budget (fun L => if p L then 0 else 1)

def Flat (f : A → ℝ) (ε : ℝ) (L : Layer A) : Prop :=
  ∀ x ∈ Icc L.lo L.hi, f x - f L.lo ≤
    (r.cut x - r.cut L.lo) * r.slope f L + r.width L * ε

theorem width_pos (L) : 0 < r.width L := sub_pos.mpr (r.strict L.lt)

def full : Layer A where
  lo := ⊥
  hi := ⊤
  lt := lt_of_le_of_ne bot_le fun he =>
    zero_ne_one (α := ℝ) (by rw [← r.bot, he, r.top])

@[simp] theorem width_full : r.width r.full = 1 := by
  change r.cut ⊤ - r.cut ⊥ = 1
  rw [r.bot, r.top, sub_zero]

@[simp] theorem slope_full (f) : r.slope f r.full = f ⊤ - f ⊥ := by
  rw [slope, width_full, div_one]
  rfl

theorem width_slope (f L) : r.width L * r.slope f L = f L.hi - f L.lo :=
  mul_div_cancel₀ _ (r.width_pos L).ne'

theorem slope_add (f g L) :
    r.slope (fun x => f x + g x) L = r.slope f L + r.slope g L := by
  rw [slope, slope, slope, ← add_div]
  ring

theorem budget_const (c) : r.Budget (fun _ => c) c := by
  refine ⟨fun x => r.cut x * c, fun L => ?_, by simp [r.top,r.bot]⟩
  rw [slope, ← sub_mul]
  exact (mul_div_cancel_left₀ _ (r.width_pos L).ne').symm.le

theorem budget_slope (f) : r.Budget (r.slope f) (f ⊤ - f ⊥) :=
  ⟨f,fun _ => le_rfl,le_rfl⟩

variable {r} {g g' : Layer A → ℝ} {p p' : Layer A → Prop} {b b' : ℝ}

theorem Budget.mono (h : r.Budget g b) (hle : ∀ L, g' L ≤ g L) (hb : b ≤ b') :
    r.Budget g' b' := by
  obtain ⟨f,hf,hv⟩ := h
  exact ⟨f,fun L => (hle L).trans (hf L),hv.trans hb⟩

theorem Budget.add (h : r.Budget g b) (h' : r.Budget g' b') :
    r.Budget (fun L => g L + g' L) (b + b') := by
  obtain ⟨f,hf,hv⟩ := h
  obtain ⟨f',hf',hv'⟩ := h'
  exact ⟨fun x => f x + f' x,
    fun L => (add_le_add (hf L) (hf' L)).trans (r.slope_add ..).ge, by linarith⟩

theorem Budget.mul (h : r.Budget g b) {c} (hc : 0 ≤ c) :
    r.Budget (fun L => c * g L) (c * b) := by
  obtain ⟨f,hf,hv⟩ := h
  refine ⟨fun x => c * f x, fun L => ?_, ?_⟩
  · rw [slope, ← mul_sub, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hf L) hc
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hv hc

theorem Budget.most (h : r.Budget g b) {c} (hc : 0 < c)
    (hn : ∀ L, 0 ≤ g L) (hp : ∀ L, g L < c → p L)
    (hb : b ≤ c*b') :
    r.Most p b' := by
  refine (h.mul (inv_nonneg.mpr hc.le)).mono (fun L => ?_) ((inv_mul_le_iff₀ hc).mpr hb)
  rw [le_inv_mul_iff₀ hc]
  split
  · simpa using hn L
  · rename_i hnp
    simpa using le_of_not_gt (mt (hp L) hnp)

theorem Most.mono (h : r.Most p b) (hp : ∀ L, p L → p' L) (hb : b ≤ b') :
    r.Most p' b' := by
  refine Budget.mono h (fun L => ?_) hb
  by_cases pl : p L
  · simp [pl,hp L pl]
  · rw [ite_eq_right pl]; split <;> simp

theorem most_all (hp : ∀ L, p L) : r.Most p 0 :=
  (r.budget_const 0).mono (fun L => by rw [ite_eq_left (hp L)]) le_rfl

theorem Most.and (h : r.Most p b) (h' : r.Most p' b') :
    r.Most (fun L => p L ∧ p' L) (b+b') := by
  refine (Budget.add h h').mono (fun L => ?_) le_rfl
  by_cases pL : p L <;> by_cases pL' : p' L <;> norm_num [pL,pL']

theorem Most.finset {ι : Type*} {s : Finset ι} {p : ι → Layer A → Prop} {b : ι → ℝ}
    (h : ∀ i ∈ s, r.Most (p i) (b i)) :
    r.Most (fun L => ∀ i ∈ s, p i L) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact most_all (by simp)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)

section Flatten

variable (r)
variable (s : Finset (A → ℝ)) (c : A → ℝ)

/-- Penalized energy used to choose a layer. -/
private def score (L) := (∑ f ∈ s, (r.slope f L)^2) - r.slope c L

private theorem variance (L B C)
    (hw : r.width B + r.width C = r.width L)
    (hs : ∀ f, r.width B * r.slope f B + r.width C * r.slope f C =
      r.width L * r.slope f L)
    {f} (hf : f ∈ s) :
    r.width B * (r.slope f B - r.slope f L)^2 ≤
      r.width B * r.score s c B + r.width C * r.score s c C - r.width L * r.score s c L := by
  have one (g) :
      r.width B * (r.slope g B - r.slope g L)^2 ≤
        r.width B * (r.slope g B)^2 + r.width C * (r.slope g C)^2 -
          r.width L * (r.slope g L)^2 := by
    have hn := mul_nonneg (r.width_pos C).le (sq_nonneg (r.slope g C - r.slope g L))
    linear_combination hn - 2 * (r.slope g L) * hs g + (r.slope g L)^2 * hw
  refine le_trans (Finset.single_le_sum (f := fun g =>
    r.width B * (r.slope g B - r.slope g L)^2)
    (fun _ _ => mul_nonneg (r.width_pos B).le (sq_nonneg _)) hf) ?_
  refine le_trans (Finset.sum_le_sum (fun g _ => one g)) ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, score]
  linarith [hs c]

private theorem small_gain {a b ε x : ℝ} (ha : 0 < a) (hab : a ≤ b) (he : 0 < ε)
    (h : a*x^2 ≤ b*ε^2) : a*x ≤ b*ε := by
  have sq : (a*x)^2 ≤ (b*ε)^2 := by
    calc
      _ = a * (a*x^2) := by ring
      _ ≤ b * (b*ε^2) :=
        mul_le_mul hab h (mul_nonneg ha.le (sq_nonneg _)) (ha.le.trans hab)
      _ = _ := by ring
  nlinarith [mul_pos (ha.trans_le hab) he]

private theorem flat_of_max {ε} (he : 0 < ε) {L}
    (h : ∀ L', r.score s c L' ≤ r.score s c L + ε^2) {f} (hf : f ∈ s) :
    r.Flat f ε L := by
  intro x hx
  have nn := (mul_pos (r.width_pos L) he).le
  rcases hx.1.eq_or_lt with eq|lo
  · rw [← eq, sub_self, sub_self, zero_mul, zero_add]; exact nn
  rcases hx.2.eq_or_lt with eq|hi
  · rw [eq, ← r.width_slope]
    exact le_add_of_nonneg_right nn
  let B : Layer A := ⟨_,_,lo⟩
  let C : Layer A := ⟨_,_,hi⟩
  have hw : r.width B + r.width C = r.width L := by simp [width,B,C]
  have vr := r.variance s c L B C hw (fun g => by simp [r.width_slope,B,C]) hf
  have lim : r.width B * (r.slope f B - r.slope f L)^2 ≤ r.width L * ε^2 := by
    refine vr.trans (sub_le_iff_le_add.mpr ?_)
    refine (add_le_add (mul_le_mul_of_nonneg_left (h B) (r.width_pos B).le)
      (mul_le_mul_of_nonneg_left (h C) (r.width_pos C).le)).trans ?_
    rw [← add_mul, hw, mul_add, add_comm]
  have hb : r.width B ≤ r.width L := hw ▸ le_add_of_nonneg_right (r.width_pos C).le
  have := small_gain (r.width_pos B) hb he lim
  rw [mul_sub, r.width_slope] at this
  exact (sub_le_iff_le_add').mp this

variable {r}

/-- Any budgeted nonnegative observable can be kept below any strict slack
above budget while simultaneously flattening finitely many tests. -/
theorem Budget.flatten (h : r.Budget g b) (hn : ∀ L, 0 ≤ g L) (hb : b < b')
    {s : Finset (A → ℝ)} (hs : ∀ f ∈ s, r.Test f) {ε} (he : 0 < ε) :
    ∃ L, g L < b' ∧ ∀ f ∈ s, r.Flat f ε L := by
  obtain ⟨k,hk⟩ := exists_gt (((s.card : ℝ) + ε^2)/(b'-b))
  have kp : 0 < k := (div_pos (add_pos_of_nonneg_of_pos (by positivity)
    (sq_pos_of_pos he)) (sub_pos.mpr hb)).trans hk
  obtain ⟨c,hc,cb⟩ := h.mul kp.le
  have bound (L) : r.score s c L ≤ s.card - k*g L := by
    refine sub_le_sub ?_ (hc L)
    simpa using (Finset.sum_le_sum (s := s) (g := fun _ => (1:ℝ)) (f := fun f =>
      (r.slope f L)^2) fun f hf => by
        obtain ⟨h₁,h₂⟩ := hs f hf L; nlinarith)
  let S := range (r.score s c)
  have bdd : BddAbove S := by
    use s.card
    rintro _ ⟨L,rfl⟩
    exact (bound L).trans (sub_le_self _ (mul_nonneg kp.le (hn L)))

  obtain ⟨_,⟨L,rfl⟩,hl⟩ := exists_lt_of_lt_csSup
    (show S.Nonempty from ⟨_,r.full,rfl⟩) (sub_lt_self _ (sq_pos_of_pos he))
  have max (L') : r.score s c L' ≤ r.score s c L + ε^2 :=
    (le_csSup bdd (mem_range_self _)).trans (sub_le_iff_le_add.mp hl.le)
  refine ⟨L, ?_, fun _ => flat_of_max r s c he max⟩
  have low : 0 - k*b ≤ r.score s c r.full :=
    sub_le_sub (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((r.slope_full c).trans_le cb)
  rw [div_lt_iff₀ (sub_pos.mpr hb)] at hk
  exact (mul_lt_mul_iff_right₀ kp).mp (by linarith [max r.full, bound L])

end Flatten

theorem Flat.mono {f ε ε' L} (h : r.Flat f ε L) (he : ε ≤ ε') : r.Flat f ε' L :=
  fun x hx => (h x hx).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (r.width_pos L).le))

end Ruler
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
