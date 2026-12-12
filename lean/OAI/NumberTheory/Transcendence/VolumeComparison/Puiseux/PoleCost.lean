module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Convolution

/-!
# Local costs with a pole

For the arithmetic bounds on Taylor transport in the periods
project (*p-adic Schanuel* §10 and *Arithmetic estimates*). A little convenience API bundling
`Pole` and `Bulk` at one place (`Quote` for matrices, `Bill` at scalar
level). No sign hypotheses on parameters by default.

Built on `Puiseux.Growth` and in part adapted from it (see especially
`quote_sum`, generalizing the calculation in `bulk_sum`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open Arith HahnSeries Filter Real
open scoped Kronecker

variable {J K X Y Z W : Type} [Fintype J] [Field K]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] {ι : Type*}

structure Quote (e : J → ℕ+) (v : Option Nat.Primes) (σ : K →+* completedAt v)
    (h : J → ℝ) (m : J → ℤ) (b : ℝ) (M : Matrix X Y (Puiseux J K)) : Prop where
  pole : Pole m M
  bulk : Bulk e m v σ b h M

variable {e : J → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {h h' : J → ℝ} {m n : J → ℤ} {b c d : ℝ} {M : Matrix X Y (Puiseux J K)}

/-- Archimedean indicator. -/
def infinity (v : Option Nat.Primes) : ℝ := if v = none then 1 else 0

@[simp] lemma infinity_none : infinity none = 1 := rfl

lemma infinity_nonneg (v) : 0 ≤ infinity v := by unfold infinity; split <;> simp

lemma Quote.mono (H : Quote e v σ h m b M)
    (hh : h ≤ h') (hh' : 0 ≤ h') (hm : m ≤ n) (hb : b ≤ c) : Quote e v σ h' n c M :=
  ⟨H.pole.mono hm, H.bulk.mono H.pole hm hb hh hh'⟩

lemma Quote.mono_b (H : Quote e v σ h m b M) (hb : b ≤ c) : Quote e v σ h m c M :=
  ⟨H.pole, H.bulk.mono_cost hb (fun _ => le_rfl)⟩

lemma Quote.submatrix (H : Quote e v σ h m b M)
    {f : Z → X} {g : W → Y} (hf : Function.Injective f) (hg : Function.Injective g) :
    Quote e v σ h m b (M.submatrix f g) :=
  ⟨pole_iff.mpr (fun x y => pole_iff.mp H.pole (f x) (g y)),
    H.bulk.mono_cost le_rfl fun i =>
      mul_le_mul_of_nonneg_right (opNorm_submatrix v ((coeffM M i).map σ) hf hg) (exp_pos _).le⟩

lemma Quote.mul (H : Quote e v σ h m b M) {N : Matrix Y Z (Puiseux J K)}
    (G : Quote e v σ h n c N) : Quote e v σ h (m+n) (b+c) (M*N) :=
  ⟨H.pole.mul G.pole, H.bulk.mul G.bulk⟩

lemma Quote.kron (H : Quote e v σ h m b M) {N : Matrix Z W (Puiseux J K)}
    (G : Quote e v σ h n c N) : Quote e v σ h (m+n) (b+c) (M ⊗ₖ N) :=
  ⟨H.pole.kron G.pole, H.bulk.kron G.bulk⟩

lemma quote_C {A : Matrix X Y K} (ha : opNorm v (A.map σ) ≤ exp b) :
    Quote e v σ h 0 b (A.map C) :=
  ⟨pole_C A, bulk_C ha⟩

lemma quote_one [DecidableEq X] : Quote e v σ h 0 0 (1 : Matrix X X (Puiseux J K)) := by
  rw [← Matrix.map_one (f := C (Γ := J → ℤ) (R := K)) (map_zero _) (map_one _)]
  exact quote_C (by rw [Matrix.map_one _ (map_zero _) (map_one _), exp_zero]; exact opNorm_one_le v)

lemma quote_sum {s : Finset ι} {A : ι → Matrix X Y (Puiseux J K)} {p : ι → ℝ}
    (H : ∀ a ∈ s, Quote e v σ h m (p a) (A a))
    (arch : v = none → ∑ a ∈ s, exp (p a) ≤ exp b)
    (fin : v ≠ none → ∀ a ∈ s, p a ≤ b) :
    Quote e v σ h m b (∑ a ∈ s, A a) := by
  refine ⟨pole_sum (fun a ha => (H a ha).pole), ?_⟩
  by_cases hv : v = none
  · refine Bulk.of_range fun t => ?_
    calc
      _ ≤ ∑ i ∈ t, ∑ a ∈ s, fiberCost e m v σ h (A a) i := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold fiberCost
        rw [coeffM_sum, show (∑ a ∈ s, coeffM (A a) i).map σ =
              ∑ a ∈ s, (coeffM (A a) i).map σ by ext; simp [Matrix.sum_apply], ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (opNorm_sum_le ..) (exp_pos _).le
      _ ≤ _ := by
        rw [Finset.sum_comm]
        exact (Finset.sum_le_sum fun a h => (H a h).bulk.range hv t).trans (arch hv)
  · exact bulk_sum (fun a ha => ((H a ha).mono_b (fin hv a ha)).bulk)
      (fun h => (hv h).elim) (fun _ => le_rfl)

lemma quote_zero : Quote e v σ h m b (0 : Matrix X Y (Puiseux J K)) := by
  simpa using (quote_sum (s := (∅ : Finset Unit)) (A := fun _ => 0) (p := 0)
    (by simp) (fun _ => by simpa using (exp_pos b).le) (by simp)
    : Quote e v σ h m b (_ : Matrix X Y (Puiseux J K)))

lemma Quote.add (H : Quote e v σ h m b M)
    {N} (G : Quote e v σ h m c N)
    (arch : v = none → exp b + exp c ≤ exp d)
    (fin : v ≠ none → max b c ≤ d) :
    Quote e v σ h m d (M + N) := by
  have : Quote e v σ h m d (∑ t : Bool, cond t M N) :=
    quote_sum (p := fun t => cond t b c)
      (by rintro (_|_) _; exact G; exact H)
      (fun hv => by simpa using arch hv)
      (by
        rintro hv (_|_) _
        · exact le_trans (le_max_right ..) (fin hv)
        · exact le_trans (le_max_left ..) (fin hv))
  simpa using this

lemma Quote.neg (H : Quote e v σ h m b M) : Quote e v σ h m b (-M) := by
  have E (i) : coeffM (-M) i = -coeffM M i := rfl
  refine ⟨fun i hi => H.pole i (by simpa only [E, neg_ne_zero] using hi),
    H.bulk.mono_cost le_rfl fun i => ?_⟩
  unfold fiberCost
  rw [E, Matrix.map_neg, opNorm_neg]
  exact map_neg σ

/-! ### Scalar interface -/

def box (f : Puiseux J K) : Matrix Unit Unit (Puiseux J K) :=
  Matrix.of fun _ _ => f

def Bill (e : J → ℕ+) (v : Option Nat.Primes) (σ : K →+* completedAt v)
    (h : J → ℝ) (m : J → ℤ) (b : ℝ) (f : Puiseux J K) : Prop :=
  Quote e v σ h m b (box f)

variable {f g : Puiseux J K}

lemma Bill.quote (H : Bill e v σ h m b f) : Quote e v σ h m b (box f) := H

lemma Bill.mono (H : Bill e v σ h m b f)
    (hh : h ≤ h') (hh' : 0 ≤ h') (hm : m ≤ n) (hb : b ≤ c) : Bill e v σ h' n c f :=
  H.quote.mono hh hh' hm hb

lemma Bill.mono_b (H : Bill e v σ h m b f) (hb : b ≤ c) : Bill e v σ h m c f :=
  H.quote.mono_b hb

lemma Quote.bill (H : Quote e v σ h m b M) (x y) : Bill e v σ h m b (M x y) :=
  H.submatrix (f := fun _ : Unit => x) (g := fun _ : Unit => y)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)

lemma Bill.smul (H : Bill e v σ h m b f) (G : Quote e v σ h n c M) :
    Quote e v σ h (m+n) (b+c) (f • M) :=
  (H.quote.kron G).submatrix (f := fun x => ((),x)) (g := fun y => ((),y))
    (fun _ _ eq => congrArg Prod.snd eq) (fun _ _ eq => congrArg Prod.snd eq)

lemma Bill.mul (H : Bill e v σ h m b f) (G : Bill e v σ h n c g) :
    Bill e v σ h (m+n) (b+c) (f*g) :=
  H.smul G.quote

lemma bill_zero : Bill e v σ h m b 0 := quote_zero

lemma bill_sum {s : Finset ι} {F : ι → Puiseux J K} {p : ι → ℝ}
    (H : ∀ a ∈ s, Bill e v σ h m (p a) (F a))
    (arch : v = none → ∑ a ∈ s, exp (p a) ≤ exp b)
    (fin : v ≠ none → ∀ a ∈ s, p a ≤ b) :
    Bill e v σ h m b (∑ a ∈ s, F a) := by
  simpa only [Matrix.sum_apply, box, Matrix.of_apply] using
    (quote_sum (fun a ha => (H a ha).quote) arch fin).bill () ()

lemma Bill.add (H : Bill e v σ h m b f)
    (G : Bill e v σ h m c g)
    (arch : v = none → exp b + exp c ≤ exp d)
    (fin : v ≠ none → max b c ≤ d) :
    Bill e v σ h m d (f + g) :=
  H.quote.add G.quote arch fin

lemma Bill.neg (H : Bill e v σ h m b f) : Bill e v σ h m b (-f) :=
  H.quote.neg

lemma unit_op (M : Matrix Unit Unit (completedAt v)) :
    opNorm v M = ‖M () ()‖ := by
  refine le_antisymm ?_ (entry_le_opNorm ..)
  calc
    _ = opNorm v (M () () • (1 : Matrix Unit Unit (completedAt v))) := by
      congr 1
      ext ⟨⟩ ⟨⟩
      simp
    _ ≤ _ := by
      rw [opNorm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (opNorm_one_le _)

lemma fiberCost_box (i) :
    fiberCost e m v σ h (box f) i =
      ‖σ (f.coeff i)‖ * exp (-depth e h (i+m)) := by
  rw [fiberCost, unit_op]; rfl

lemma Bill.support (H : Bill e v σ h m b f) (i) (hi : i ∈ f.support) : 0 ≤ i + m :=
  pole_iff.mp H.quote.pole () () i hi

lemma Bill.norm_le (H : Bill e v σ h m b f) (i) :
    ‖σ (f.coeff i)‖ ≤ exp (b + depth e h (i+m)) :=
  (entry_le_opNorm v _ () ()).trans (H.quote.bulk.guard i)

lemma Bill.range (H : Bill e v σ h m b f) (hv : v = none) (s : Finset (J → ℤ)) :
    ∑ i ∈ s, ‖σ (f.coeff i)‖ * exp (-depth e h (i+m)) ≤ exp b := by
  simpa only [fiberCost_box] using H.quote.bulk.range hv s

lemma bill_single {j : J → ℤ} {x : K} (hm : 0 ≤ j + m)
    (hx : ‖σ x‖ ≤ exp (b + depth e h (j+m))) :
    Bill e v σ h m b (single j x) := by
  classical
  refine ⟨pole_iff.mpr fun _ _ i hi => ?_, Bulk.of_range fun s => ?_⟩
  · by_cases hj : i = j
    · exact hj.symm ▸ hm
    · simp [box, hj] at hi
  simp_rw [fiberCost_box, coeff_single]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single_of_mem j hj, ite_eq_left rfl]
    · rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), ← exp_add]
      exact hx
    · intro i _ h
      simp [h]
  · rw [Finset.sum_eq_zero]
    · exact (exp_pos _).le
    · intro i hi
      simp [ne_of_mem_of_not_mem hi hj]

lemma bill_C {x : K} (hx : ‖σ x‖ ≤ exp b) : Bill e v σ h 0 b (C x) :=
  bill_single (j := 0) (by simp) (by simpa)

lemma bill_one : Bill e v σ h 0 0 1 := by
  simpa only [map_one] using (bill_C (v := v) (σ := σ) (e := e)
    (h := h) (x := 1) (b := 0) (by simp))

lemma bill_prod {s : Finset ι} {F : ι → Puiseux J K} {p : ι → ℝ} {r : ι → (J → ℤ)}
    (H : ∀ i ∈ s, Bill e v σ h (r i) (p i) (F i)) :
    Bill e v σ h (∑ i ∈ s, r i) (∑ i ∈ s, p i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bill_one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact (H i (Finset.mem_insert_self ..)).mul (ih (fun j hj =>
      H j (Finset.mem_insert_of_mem hj)))

lemma Bill.pow (H : Bill e v σ h m b f) (p : ℕ) :
    Bill e v σ h (p • m) (p*b) (f^p) := by
  simpa using bill_prod (s := Finset.range p) (fun _ _ => H)

/-- Pass to the coefficientwise limit (discrete topology). -/
lemma quote_closed {l : Filter ι} [l.NeBot] {A : ι → Matrix X Y (Puiseux J K)}
    (H : ∀ᶠ i in l, Quote e v σ h m b (A i))
    (hl : ∀ j, ∀ᶠ i in l, coeffM (A i) j = coeffM M j) :
    Quote e v σ h m b M := by
  refine ⟨fun j hj => ?_, fun j => ?_, fun hv s => ?_⟩
  · obtain ⟨i, hi, hij⟩ := (H.and (hl j)).exists
    exact hi.pole j (hij.symm ▸ hj)
  · obtain ⟨i, hi, hij⟩ := (H.and (hl j)).exists
    rw [fiberCost, ← hij]
    exact hi.bulk.single j
  · obtain ⟨i, hi, his⟩ := (H.and ((eventually_all_finset s).mpr (fun j _ => hl j))).exists
    refine le_trans ?_ (hi.bulk.range hv s)
    refine Finset.sum_le_sum fun j hj => ?_
    rw [fiberCost, ← his j hj]
    exact le_rfl

lemma bill_closed {l : Filter ι} [l.NeBot] {F : ι → Puiseux J K}
    (H : ∀ᶠ i in l, Bill e v σ h m b (F i))
    (hl : ∀ j, ∀ᶠ i in l, (F i).coeff j = f.coeff j) :
    Bill e v σ h m b f :=
  quote_closed (A := fun i => box (F i)) H
    (fun j => (hl j).mono (fun _ hh => Matrix.ext (fun _ _ => hh)))

/-- Change slopes (and possibly the coefficients). -/
lemma Quote.modify {N : Matrix X Y (Puiseux J K)} (H : Quote e v σ h m b M)
    (p : Pole n N)
    (fee : ∀ i, fiberCost e n v σ h' N i ≤ fiberCost e m v σ h M i * exp (c-b)) :
    Quote e v σ h' n c N := by
  have clip {r} (hr : r ≤ exp b) : r * exp (c-b) ≤ exp c :=
    (mul_le_mul_of_nonneg_right hr (exp_pos _).le).trans
      (by rw [← exp_add, add_sub_cancel])
  refine ⟨p, fun i => (fee i).trans (clip (H.bulk.single i)), fun hv s => ?_⟩
  refine (Finset.sum_le_sum (fun i _ => fee i)).trans ?_
  rw [← Finset.sum_mul]
  exact clip (H.bulk.range hv s)

/-- Change slopes/pole with an offset discount on the support. -/
lemma Quote.discount (H : Quote e v σ h m b M)
    (hd : ∀ i, coeffM M i ≠ 0 →
      0 ≤ i+n ∧ b + depth e h (i+m) ≤ c + depth e h' (i+n)) :
    Quote e v σ h' n c M := by
  refine H.modify (fun i hi => (hd i hi).1) fun i => ?_
  unfold fiberCost
  by_cases hi : coeffM M i = 0
  · simp [hi]
  rw [mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [(hd i hi).2])) (opNorm_nonneg ..)

lemma Bill.discount (H : Bill e v σ h m b f)
    (hd : ∀ i ∈ f.support, 0 ≤ i+n ∧ b + depth e h (i+m) ≤ c + depth e h' (i+n)) :
    Bill e v σ h' n c f :=
  H.quote.discount fun i hi => hd i (fun hf => hi (Matrix.ext fun _ _ => hf))

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
