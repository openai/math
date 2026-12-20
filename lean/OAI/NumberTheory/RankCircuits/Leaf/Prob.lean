module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Leaf

structure Prob (A : Type*) where
  avg : (A → ℝ) → ℝ
  avg_const : ∀ c, avg (fun _ => c) = c
  avg_add (f g : A → ℝ) : avg (fun x => f x + g x) = avg f + avg g
  mul_avg (c : ℝ) (f : A → ℝ) : c * avg f = avg (fun x => c * f x)
  avg_mono {f g : A → ℝ} : (∀ x, f x ≤ g x) → avg f ≤ avg g

namespace Prob

attribute [simp] avg_const

variable {A B C D : Type*} (p : Prob A)

theorem ext {p q : Prob A} (h : ∀ f, p.avg f = q.avg f) : p = q := by
  cases p; cases q; congr; exact funext h

theorem avg_congr {f g : A → ℝ} (h : ∀ x, f x = g x) : p.avg f = p.avg g :=
  congrArg _ (funext h)

theorem avg_mul (f : A → ℝ) (c : ℝ) : p.avg f * c = p.avg (fun x => f x * c) := by
  rw [mul_comm, mul_avg]
  exact p.avg_congr fun _ => mul_comm ..

theorem avg_neg (f : A → ℝ) : p.avg (fun x => - f x) = -p.avg f := by
  simpa using (p.mul_avg (-1) f).symm

theorem avg_sub (f g : A → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [sub_eq_add_neg, avg_add, avg_neg]

theorem avg_le {f : A → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : p.avg f ≤ c :=
  (p.avg_mono h).trans (p.avg_const _).le

theorem le_avg {f : A → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ p.avg f :=
  (p.avg_const _).symm.le.trans (p.avg_mono h)

theorem avg_sum (s : Finset B) (f : A → B → ℝ) :
    p.avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, p.avg (fun x => f x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, avg_add, ih]

theorem nonempty (p : Prob A) : Nonempty A := by
  by_contra! h
  simpa using p.avg_congr (f := fun _ => 0) (g := fun _ => 1) (fun a => isEmptyElim a)

/-- Probability of a predicate. -/
def event (s : A → Prop) : ℝ :=
  p.avg fun x => if s x then 1 else 0

theorem event_eq (s : A → Prop) [DecidablePred s] :
    p.event s = p.avg (fun x => if s x then 1 else 0) := by
  unfold event
  apply p.avg_congr
  intro x
  split_ifs <;> rfl

theorem event_nonneg (s : A → Prop) : 0 ≤ p.event s := by
  unfold event
  exact p.le_avg fun x => by split <;> norm_num

theorem event_le_one (s : A → Prop) : p.event s ≤ 1 := by
  unfold event
  exact p.avg_le fun x => by split <;> norm_num

theorem event_mono {s t : A → Prop} (h : ∀ x, s x → t x) : p.event s ≤ p.event t := by
  unfold event
  apply p.avg_mono
  intro x
  split
  · rename_i hx
    rw [ite_eq_left (h x hx)]
  · split <;> norm_num

/-- Singleton probability. -/
def mass (x : A) : ℝ :=
  p.event (· = x)

theorem mass_nonneg (x : A) : 0 ≤ p.mass x := p.event_nonneg _
theorem mass_le_one (x : A) : p.mass x ≤ 1 := p.event_le_one _

theorem avg_ite (x : A) [DecidableEq A] (f : A → ℝ) :
    p.avg (fun y => if y = x then f y else 0) = p.mass x * f x := by
  rw [mass, event_eq, avg_mul]
  apply p.avg_congr
  intro y
  split_ifs with h
  · subst y; rw [one_mul]
  · rw [zero_mul]

theorem avg_eq_sum [Fintype A] (f : A → ℝ) :
    p.avg f = ∑ x, p.mass x * f x := by
  have h := p.avg_sum Finset.univ fun y x => if y = x then f y else 0
  simpa [avg_ite] using h

@[simp] theorem sum_mass [Fintype A] : ∑ x, p.mass x = 1 := by
  simpa using (p.avg_eq_sum (fun _ => 1)).symm

theorem mass_ext [Finite A] {p q : Prob A} (h : ∀ x, p.mass x = q.mass x) : p = q := by
  let := Fintype.ofFinite A
  exact ext fun f => by rw [p.avg_eq_sum, q.avg_eq_sum, funext h]

theorem avg_mono_support [Finite A] {f g : A → ℝ}
    (h : ∀ x, 0 < p.mass x → f x ≤ g x) : p.avg f ≤ p.avg g := by
  let := Fintype.ofFinite A
  rw [avg_eq_sum, avg_eq_sum]
  apply Finset.sum_le_sum
  intro x _
  rcases (p.mass_nonneg x).eq_or_lt with hx|hx
  · rw [← hx, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem avg_comm [Finite A] (q : Prob B) (f : A → B → ℝ) :
    p.avg (fun x => q.avg (f x)) = q.avg (fun y => p.avg (f · y)) := by
  let := Fintype.ofFinite A
  simp only [p.avg_eq_sum, q.avg_sum, q.mul_avg]

def ofMass [Finite A] (m : A → ℝ) (h : ∀ x, 0 ≤ m x) (hs : ∑ᶠ x, m x = 1) :
    Prob A where
  avg f := ∑ᶠ x, m x * f x
  avg_const c := by
    let := Fintype.ofFinite A
    rw [finsum_eq_sum_of_fintype] at hs ⊢
    rw [← Finset.sum_mul, hs, one_mul]
  avg_add f g := by
    let := Fintype.ofFinite A
    simp only [finsum_eq_sum_of_fintype, mul_add, Finset.sum_add_distrib]
  mul_avg c f := by
    let := Fintype.ofFinite A
    simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  avg_mono hh := by
    let := Fintype.ofFinite A
    simp only [finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh x) (h x)

@[simp] theorem mass_ofMass [Finite A] (m : A → ℝ) (h hs) (x : A) :
    (ofMass m h hs).mass x = m x := by
  let := Fintype.ofFinite A
  simp [mass, event, ofMass, finsum_eq_sum_of_fintype]

/-- Point mass. -/
def point (x : A) : Prob A where
  avg f := f x
  avg_const _ := rfl
  avg_add _ _ := rfl
  mul_avg _ _ := rfl
  avg_mono h := h x

@[simp] theorem avg_point (x : A) (f : A → ℝ) : (point x).avg f = f x := rfl

theorem mass_point [DecidableEq A] (x y : A) : (point x).mass y = if x = y then 1 else 0 := by
  rw [mass, event_eq, avg_point]

def bind (q : A → Prob B) : Prob B where
  avg f := p.avg fun x => (q x).avg f
  avg_const c := by simp
  avg_add f g := by simp only [avg_add]
  mul_avg c f := by simp only [mul_avg]
  avg_mono h := p.avg_mono fun x => (q x).avg_mono h

def map (f : A → B) : Prob B := p.bind (point <| f ·)

def prod (q : Prob B) : Prob (A × B) :=
  p.bind fun x => q.map (x, ·)

@[simp] theorem avg_map (f : A → B) (g : B → ℝ) :
    (p.map f).avg g = p.avg (fun x => g (f x)) := rfl

@[simp] theorem avg_prod (q : Prob B) (f : A × B → ℝ) :
    (p.prod q).avg f = p.avg (fun x => q.avg (fun y => f (x,y))) := rfl

@[simp] theorem map_id : p.map (fun x => x) = p := rfl
@[simp] theorem map_map (f : A → B) (g : B → C) :
    (p.map f).map g = p.map (fun x => g (f x)) := rfl

theorem event_map (f : A → B) (s : B → Prop) :
    (p.map f).event s = p.event (fun x => s (f x)) := by
  unfold event
  rw [avg_map]

theorem mass_map (f : A → B) (b : B) :
    (p.map f).mass b = p.event (fun x => f x = b) :=
  p.event_map f _

theorem mass_map_ge (f : A → B) (a : A) : p.mass a ≤ (p.map f).mass (f a) := by
  rw [mass_map, mass]
  exact p.event_mono fun _ => congrArg f

theorem mass_map_inj {f : A → B} (hf : Function.Injective f) (a : A) :
    (p.map f).mass (f a) = p.mass a := by
  simp only [mass_map, hf.eq_iff]
  rfl

@[simp] theorem mass_prod (q : Prob B) (z : A × B) :
    (p.prod q).mass z = p.mass z.1 * q.mass z.2 := by
  rcases z with ⟨a,b⟩
  unfold mass event
  rw [avg_prod, p.avg_mul]
  apply p.avg_congr
  intro x
  rw [q.mul_avg]
  apply q.avg_congr
  intro y
  simp only [Prod.mk.injEq]
  split_ifs with h h₁ h₂ <;> simp_all

@[simp] theorem map_fst (q : Prob B) :
    (p.prod q).map Prod.fst = p := ext fun _ => by simp
@[simp] theorem map_snd (q : Prob B) :
    (p.prod q).map Prod.snd = q := ext fun _ => by simp

theorem map_prod (q : Prob B) (f : A → C) (g : B → D) :
    (p.prod q).map (fun z => (f z.1, g z.2)) = (p.map f).prod (q.map g) := rfl

theorem map_swap [Finite A] (q : Prob B) :
    (p.prod q).map Prod.swap = q.prod p :=
  ext fun f => p.avg_comm q (fun x y => f (y,x))

/-- Total variation (use on finite alphabets). -/
def tv (q : Prob A) : ℝ :=
  p.event (fun x => p.mass x ≥ q.mass x) - q.event (fun x => p.mass x ≥ q.mass x)

/-- Entropy (use on finite alphabets). -/
def entropy : ℝ :=
  p.avg (fun x => -Real.log (p.mass x))

end Prob

def unif (A : Type*) [Finite A] [Nonempty A] : Prob A :=
  Prob.ofMass (fun _ => (Nat.card A : ℝ)⁻¹)
    (fun _ => by positivity) (by
      let := Fintype.ofFinite A
      rw [finsum_eq_sum_of_fintype]
      simp [Nat.card_eq_fintype_card, Fintype.card_ne_zero])

variable {A B : Type*} [Finite A] [Nonempty A] [Finite B] [Nonempty B]

@[simp] theorem mass_unif (x : A) : (unif A).mass x = (Nat.card A : ℝ)⁻¹ :=
  Prob.mass_ofMass ..

@[simp] theorem prod_unif : (unif A).prod (unif B) = unif (A × B) := by
  apply Prob.mass_ext
  intro z
  rw [Prob.mass_prod, mass_unif, mass_unif, mass_unif,
    Nat.card_prod, Nat.cast_mul, mul_inv]

theorem map_unif (e : A ≃ B) :
    (unif A).map e = unif B := by
  apply Prob.mass_ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Prob.mass_map_inj _ e.injective, mass_unif, mass_unif,
    Nat.card_congr e]

end OAI.NumberTheory.RankCircuits.Leaf
