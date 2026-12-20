module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Means on arbitrary sets

We use expectations on bounded real-valued functions and
separation by Riesz extension. Adopt the convenience of total
linearity: values outside the bounded functions are synthetic,
carrying no positivity guarantees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Mean

variable {I J : Type*}

def Bounded (f : I → ℝ) : Prop := ∃ C : ℝ, ∀ i, |f i| ≤ C

namespace Bounded

variable {f g : I → ℝ}

lemma const (c : ℝ) : Bounded (fun _ : I => c) := ⟨_, fun _ => le_rfl⟩

lemma comp (h : Bounded f) (m : J → I) : Bounded (fun j => f (m j)) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun j => h _⟩

lemma add (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i + g i) := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  exact ⟨_, fun i => (abs_add_le ..).trans (add_le_add (hf i) (hg i))⟩

lemma neg (h : Bounded f) : Bounded (fun i => -f i) := by
  simpa [Bounded]

lemma sub (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i * g i) := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  refine ⟨C*D, fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hf i) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hf i))

lemma const_mul (h : Bounded f) (c : ℝ) : Bounded (fun i => c * f i) :=
  (const c).mul h

lemma sum {F : J → I → ℝ} {s : Finset J} (h : ∀ j ∈ s, Bounded (F j)) :
    Bounded (fun i => ∑ j ∈ s, F j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (I:=I) 0)
  | insert j s hj ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hj] using h.1.add (ih h.2)

lemma sandwich {u : I → ℝ} (hf : Bounded f) (hg : Bounded g)
    (h : ∀ i, f i ≤ u i) (k : ∀ i, u i ≤ g i) :
    Bounded u := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  refine ⟨max C D, fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · exact (neg_le_neg (le_max_left ..)).trans ((abs_le.mp (hf i)).1.trans (h i))
  · exact (k i).trans ((abs_le.mp (hg i)).2.trans (le_max_right ..))

end Bounded
end Mean

structure Mean (I : Type*) where
  avg : (I → ℝ) → ℝ
  const (c : ℝ) : avg (fun _ => c) = c
  add (f g : I → ℝ) : avg (fun i => f i + g i) = avg f + avg g
  const_mul (c : ℝ) (f : I → ℝ) : avg (fun i => c * f i) = c * avg f
  mono {f g} (hf : Mean.Bounded f) (hg : Mean.Bounded g)
    (h : ∀ i, f i ≤ g i) : avg f ≤ avg g

namespace Mean

attribute [simp] const add const_mul

variable {I J : Type*} (E : Mean I)

include E in
lemma nonempty : Nonempty I := by
  by_contra h
  have : IsEmpty I := not_nonempty_iff.mp h
  exact zero_ne_one ((E.const 0).symm.trans ((congrArg E.avg (Subsingleton.elim ..)).trans (E.const 1)))

@[simp] lemma neg (f : I → ℝ) : E.avg (fun i => -f i) = -E.avg f := by
  simpa using E.const_mul (-1) f

@[simp] lemma sub (f g : I → ℝ) : E.avg (fun i => f i - g i) = E.avg f - E.avg g := by
  simp [sub_eq_add_neg]

@[simp] lemma mul_const (f : I → ℝ) (c : ℝ) : E.avg (fun i => f i * c) = E.avg f * c := by
  simp [mul_comm _ c]

@[simp] lemma div_const (f : I → ℝ) (c : ℝ) : E.avg (fun i => f i / c) = E.avg f / c := by
  simp [div_eq_mul_inv]

@[simp] lemma sum (s : Finset J) (F : J → I → ℝ) :
    E.avg (fun i => ∑ j ∈ s, F j i) = ∑ j ∈ s, E.avg (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s h ih => simp [h, ih]

lemma le_const {f : I → ℝ} {c : ℝ} (hf : Bounded f) (h : ∀ i, f i ≤ c) :
    E.avg f ≤ c :=
  (E.mono hf (.const c) h).trans_eq (E.const c)

lemma ge_const {f : I → ℝ} {c : ℝ} (hf : Bounded f) (h : ∀ i, c ≤ f i) :
    c ≤ E.avg f :=
  (E.const c).symm.trans_le (E.mono (.const c) hf h)

def map (m : I → J) : Mean J where
  avg f := E.avg fun i => f (m i)
  const c := E.const c
  add _ _ := E.add _ _
  const_mul _ _ := E.const_mul _ _
  mono hf hg h := E.mono (hf.comp m) (hg.comp m) fun _ => h _

lemma map_avg (m : I → J) (f : J → ℝ) :
    (E.map m).avg f = E.avg (fun i => f (m i)) := rfl

/-- A mean satisfying every test exists if the tests are closed
under addition and each has nonnegative supremum. -/
theorem exists_by_tests (Test : (I → ℝ) → Prop)
    (h0 : Test 0)
    (hadd : ∀ f g, Test f → Test g → Test (f + g))
    (hsup : ∀ f, Test f → ∀ b : ℝ, (∀ i, f i ≤ b) → 0 ≤ b) :
    ∃ E : Mean I, ∀ f, Test f → Bounded f → 0 ≤ E.avg f := by
  obtain ⟨i⟩ : Nonempty I := by
    by_contra h
    have : IsEmpty I := not_nonempty_iff.mp h
    exact (neg_lt_zero.mpr zero_lt_one).not_ge (hsup 0 h0 (-1) (fun i => isEmptyElim i))

  let B : Submodule ℝ (I → ℝ) := {
    carrier := {f | Bounded f}
    zero_mem' := .const 0
    add_mem' := Bounded.add
    smul_mem' := fun c _ h => Bounded.const_mul h c }
  let p : B →ₗ.[ℝ] ℝ := {
    domain := {
      carrier := {f | ∀ j, f.val j = f.val i}
      zero_mem' := fun _ => rfl
      add_mem' := fun hf hg j => congrArg₂ (· + ·) (hf j) (hg j)
      smul_mem' := fun c _ hf j => congrArg (c * ·) (hf j) }
    toFun := {
      toFun := fun f => f.val.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } }

  -- Cone generated by tests with bounded additive loss at every scale
  let C : PointedCone ℝ B := {
    carrier := {x | ∃ c : ℝ, ∀ r : ℝ, 0 ≤ r →
      ∃ f, Test f ∧ ∀ j, f j ≤ r * x.val j + c}
    zero_mem' := ⟨0, fun _ _ => ⟨0, h0, by simp⟩⟩
    add_mem' := by
      rintro x y ⟨c,h⟩ ⟨d,k⟩
      refine ⟨c+d, fun r hr => ?_⟩
      obtain ⟨f,hf,lf⟩ := h r hr
      obtain ⟨g,hg,lg⟩ := k r hr
      refine ⟨_, hadd f g hf hg, fun j => ?_⟩
      change f j + g j ≤ r * (x.val j + y.val j) + _
      rw [mul_add, add_add_add_comm]
      exact add_le_add (lf _) (lg _)
    smul_mem' := by
      rintro ⟨a,ha⟩ x ⟨c,h⟩
      refine ⟨c, fun r hr => ?_⟩
      obtain ⟨f,hf,lf⟩ := h _ (mul_nonneg hr ha)
      exact ⟨f, hf, fun j => (lf j).trans_eq (congrArg (· + c) (mul_assoc ..))⟩ }

  let pc (c : ℝ) : p.domain := ⟨⟨fun _ => c, Bounded.const c⟩, fun _ => rfl⟩
  have good (x : B) (hx : ∀ j, 0 ≤ x.val j) : x ∈ C :=
    ⟨0, fun r hr => ⟨0, h0, fun j => by rw [add_zero]; exact mul_nonneg hr (hx j)⟩⟩

  obtain ⟨g,hp,hg⟩ := riesz_extension C p
    (by
      rintro x ⟨c,h⟩
      by_contra! hn
      obtain ⟨r, hr, lt⟩ : ∃ r : ℝ, 0 ≤ r ∧ r * p x + c < 0 := by
        obtain ⟨r,hr⟩ := exists_nat_gt (c / (-p x))
        refine ⟨r, Nat.cast_nonneg _, ?_⟩
        rw [div_lt_iff₀ (neg_pos.mpr hn), mul_neg] at hr
        linarith only [hr]
      obtain ⟨f,hf,lf⟩ := h r hr
      refine lt.not_ge (hsup f hf _ (fun j => ?_))
      exact (lf j).trans_eq (by rw [x.property j]; rfl))
    (by
      intro y
      obtain ⟨c,hc⟩ := y.property
      exact ⟨pc c, good _ fun j => neg_le_iff_add_nonneg'.mp (abs_le.mp (hc j)).1⟩)
  obtain ⟨e,he⟩ := g.exists_extend
  have ok (x : B) : e x.val = g x := LinearMap.congr_fun he x
  refine ⟨{
    avg := e
    const := fun c => (ok (pc c).val).trans (hp (pc c))
    add := fun _ _ => map_add e ..
    const_mul := fun c _ => map_smul e c _
    mono := fun {f g} hf hg' h => sub_nonneg.mp (by
      rw [← map_sub]
      exact ((ok ⟨g-f,hg'.sub hf⟩).ge).trans' (hg _ (good _ fun j => sub_nonneg.mpr (h j))))
  }, fun f hf hb => ?_⟩
  refine (ok ⟨f,hb⟩).ge.trans' (hg _ ?_)
  obtain ⟨c,hc⟩ := hb
  refine ⟨c, fun r hr => ⟨⌊r⌋₊ • f, ?_, fun j => ?_⟩⟩
  · generalize ⌊r⌋₊ = n
    induction n with
    | zero => rwa [zero_smul]
    | succ n ih => rw [succ_nsmul]; exact hadd _ _ ih hf
  · rw [Pi.smul_apply, nsmul_eq_mul]
    change _ ≤ r * f j + c
    rw [add_comm, ← sub_le_iff_le_add, ← sub_mul]
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hr))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [Nat.lt_floor_add_one r])).trans (hc j)

section Invariant

variable [AddCommMonoid I]

private inductive Cob : ℕ → (I → ℝ) → Prop
  | nil : Cob 0 0
  | cons {n f} (h : Cob n f) {g} (hg : Bounded g) (a : I) :
      Cob (n+1) (fun x => f x + (g (x+a)-g x))

private lemma cob_sum {f : I → ℝ} {n} (h : Cob n f) (s : Finset J) (y : J → I) :
    Cob n (fun x => ∑ j ∈ s, f (x+y j)) := by
  induction h with
  | nil => simp; exact Cob.nil
  | @cons n f _ g hg a ih =>
    have h : Bounded (fun x => ∑ j ∈ s, g (x+y j)) :=
      Bounded.sum (F := fun j x => g (x+y j)) fun j _ => hg.comp _
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_right_comm _ a] using
      ih.cons h a

private lemma cob_add {f g : I → ℝ} {n m} (hf : Cob n f) (hg : Cob m g) :
    Cob (n+m) (f+g) := by
  induction hg with
  | nil => simpa
  | cons _ h a ih =>
    simp only [← add_assoc]
    convert ih.cons h a using 1
    ext; exact (add_assoc ..).symm

private lemma cob_sup {f : I → ℝ} {n} (h : Cob n f) (b : ℝ) (h' : ∀ i, f i ≤ b) :
    0 ≤ b := by
  induction n generalizing f b with
  | zero => cases h with | nil => exact h' 0
  | succ n ih =>
    cases h with
    | @cons _ u hu g hg a =>
      obtain ⟨c,hc⟩ := hg
      by_contra! hb
      obtain ⟨N,hN⟩ := exists_nat_gt (2*c / -b)
      rw [div_lt_iff₀ (by linarith), mul_neg] at hN
      refine (show N * b + 2*c < (0:ℝ) by linarith only [hN]).not_ge
        (ih (cob_sum hu (Finset.range N) (fun i => i • a)) _ (fun x => ?_))
      have t := Finset.sum_range_sub (fun i => g (x+i • a)) N
      simp only [add_nsmul, one_nsmul, ← add_assoc, zero_nsmul, add_zero] at t
      rw [← sub_le_iff_le_add]
      calc
        _ ≤ (∑ i ∈ Finset.range N, u (x+i • a)) + (g (x+N • a) - g x) := by
          linarith only [(abs_le.mp (hc x)).2, (abs_le.mp (hc (x+N • a))).1]
        _ ≤ _ := by
          rw [← t, ← Finset.sum_add_distrib]
          simpa using (Finset.sum_le_sum (s := Finset.range N) (fun i _ => h' (x+i • a)))

/-- Invariant mean for a commutative monoid. -/
theorem invariant : ∃ E : Mean I, ∀ f, Bounded f → ∀ a, E.avg (fun i => f (i+a)) = E.avg f := by
  obtain ⟨E,hE⟩ := exists_by_tests (I := I) (fun f => ∃ n, Cob n f)
    ⟨_,Cob.nil⟩ (by rintro f g ⟨_,hf⟩ ⟨_,hg⟩; exact ⟨_,cob_add hf hg⟩)
    (by rintro f ⟨_,hf⟩; exact cob_sup hf)
  refine ⟨E, fun f hf a => ?_⟩
  have h {f} (hf : Bounded f) : E.avg f ≤ E.avg (fun i => f (i+a)) := by
    rw [← sub_nonneg, ← E.sub]
    exact hE _ ⟨_, by simpa using Cob.nil.cons hf a⟩ ((hf.comp (·+a)).sub hf)
  exact le_antisymm (by simpa using h hf.neg) (h hf)

end Invariant
end Mean

end OAI.NumberTheory.RankCircuits
