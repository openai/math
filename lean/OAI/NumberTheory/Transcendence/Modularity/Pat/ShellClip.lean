module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Global
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Output

/-!
# Eliminating St probes

Formal combinatorial part of signed testing. Replace a St probe
with the difference between a signed Iwahori test and d spherical
tests (d=2 in p=2, d=1 otherwise).

A property of multiplicities that is closed under subtraction, such as
trace representability, transfers from all *clippings* (each St probe
independently replaced with either of those tests) to the original problem.

`ClipLaws` is the required local input.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)

namespace Pat

open Filter Function

variable {p q : Primes}

def slot (p q : Primes) (s : ℤ) (e : Entry) : Set (GLq q × ℂ) :=
  {x | s ≠ 0 ∧ x = (GLq.W q, -pick p q s e)}

def clip (c : Bool) : Probe q → Test ℂ (GLq q)
  | .basic t => t
  | .st _ =>
    if c then Test.triv ℂ (GLq.co_I q)
    else Test.triv ℂ (GLq.co_K q)

def sign (p : Primes) (c : Bool) : Probe q → ℤ
  | .basic _ => 0
  | .st s => if 2 < p.val ∧ c then s else 0

def clipMult (p : Primes) (c : Bool) (b : Probe q) (e : Entry) : ℕ :=
  Module.finrank ℂ ((clip c b).Eigen (e.loc q) (slot p q (sign p c b) e))

def clipped (p : Primes) (C : Primes → Bool) (P : Panel) (e : Entry) : ℕ :=
  ∏ᶠ q, clipMult p (C q) (P q) e

lemma clip_sph (c : Bool) : clip c .sph = Test.triv ℂ (GLq.co_K q) := rfl

lemma clip_basic (c : Bool) (t : Test ℂ (GLq q)) : clip c (.basic t) = t := rfl

lemma sign_basic (c : Bool) {b : Probe q} (h : b.Basic) : sign p c b = 0 := by
  obtain ⟨_, rfl⟩ := h
  rfl

lemma slot_zero (e : Entry) : slot p q 0 e = ∅ := by simp [slot]

lemma clipMult_zero (c : Bool) (b : Probe q) (h : sign p c b = 0) (e : Entry) :
    clipMult p c b e = (clip c b).mult (e.loc q) := by
  rw [clipMult, h, slot_zero, Test.eigen_empty, finrank_top]
  rfl

lemma clipMult_basic (c : Bool) {b : Probe q} (h : b.Basic) (e : Entry) :
    clipMult p c b e = b.mult p (e.loc q) := by
  rw [clipMult_zero c b (sign_basic c h)]
  obtain ⟨_, rfl⟩ := h
  rfl

lemma clipped_basic (C : Primes → Bool) {P : Panel} (h : P.Basic) :
    clipped p C P = P.mult p :=
  funext fun e => finprod_congr fun q => clipMult_basic _ (h q) e

def sphereCost (p : Primes) : ℕ := if 2 < p.val then 1 else 2

class ClipLaws : Prop where
  ae (p : Primes) (e : Entry) :
    ∀ᶠ q in cofinite, (Probe.sph (q := q)).mult p (e.loc q) = 1
  st {p q : Primes} {ρ : Res p} (hρ : ρ.Good) (hne : q ≠ p)
    {e : Entry} (he : e.Residual ρ) {s : ℤ} (hs : s^2 = 1) :
    let b : Probe q := .st s
    clipMult p true b e = b.mult p (e.loc q) + sphereCost p * clipMult p false b e

namespace Shell
variable {ρ : Res p}
variable (p)

def term (S : Finset Primes) (C : Primes → Bool) (P : Panel) (e : Entry) (q : Primes) : ℕ :=
  if q ∈ S then (P q).mult p (e.loc q) else clipMult p (C q) (P q) e

def product (S : Finset Primes) (C : Primes → Bool) (P : Panel) (e : Entry) : ℕ :=
  ∏ᶠ q, term p S C P e q

lemma empty (C) (P : Panel) :
    product p ∅ C P = clipped p C P := by
  funext e; simp [product, term, clipped]

lemma full {S : Finset Primes} (C) {P : Panel} (h : ∀ q, q ∉ S → (P q).Basic) :
    product p S C P = P.mult p := by
  refine funext fun e => finprod_congr fun q => ?_
  unfold term
  split
  · rfl
  · exact clipMult_basic _ (h q ‹_›) e

variable {p} {P : Panel} (h : P.Good p)
variable [ClipLaws]
include h

lemma split (S C e q) :
    product p S C P e = term p S C P e q * ∏ᶠ l ≠ q, term p S C P e l := by
  suffices ∀ᶠ l in cofinite, term p S C P e l = 1 from (mul_finprod_cond_ne q this).symm
  filter_upwards [h.ae, ClipLaws.ae p e] with l hl one
  rw [term, hl, clipMult_basic _ Probe.sph_basic]
  simp [one]

lemma insert_eq (hρ : ρ.Good) (nb : ¬ (P q).Basic) {S : Finset Primes} (hq : q ∉ S)
    (C : Primes → Bool) {e} (he : e.Residual ρ) :
    product p S (update C q true) P e =
      product p (insert q S) C P e + sphereCost p * product p S (update C q false) P e := by
  rw [split h _ _ _ q, split h _ _ _ q, split h _ _ _ q]
  have off c : (∏ᶠ l ≠ q, term p S (update C q c) P e l) =
        ∏ᶠ l ≠ q, term p (insert q S) C P e l := by
    refine finprod_congr fun l => finprod_congr fun ne => ?_
    simp [term, ne]
  rw [off, off, ← mul_assoc, ← add_mul]
  congr 1
  have ne : q ≠ p := by rintro rfl; exact nb h.tidy.basic
  have good := h.probe q
  simp only [term, update_self, hq, ↓reduceIte, Finset.mem_insert_self]
  cases eq : P q with
  | basic => exact (nb ⟨_, eq⟩).elim
  | st => rw [eq] at good; exact ClipLaws.st hρ ne he good

end Shell

section
open Shell
variable [ClipLaws] {ρ : Res p}

theorem shell {X : Type*} (hρ : ρ.Good)
    (P : X → Panel) (h : ∀ x, (P x).Good p)
    {A : Panel} (ha : A.Good p) (same : ∀ x l, (P x l).Basic ↔ (A l).Basic)
    (B : (X → Entry → ℕ) → Prop)
    (sub : ∀ {u v w}, B u → B v →
      (∀ x e, e.Residual ρ → u x e = w x e + sphereCost p * v x e) → B w)
    (start : ∀ C, B (fun x => clipped p C (P x))) :
    B (fun x => (P x).mult p) := by
  have recu (S : Finset Primes) (hs : ∀ q ∈ S, ¬ (A q).Basic) (C) :
      B (fun x => product p S C (P x)) := by
    induction S using Finset.induction generalizing C with
    | empty => simpa only [Shell.empty] using start C
    | insert q S hq ih =>
      specialize ih (fun l hl => hs l (Finset.mem_insert_of_mem hl))
      refine sub (ih (update C q true)) (ih (update C q false)) (fun x _ =>
        insert_eq (h x) hρ ?_ hq C)
      rw [same]
      exact hs q (Finset.mem_insert_self ..)
  have fin : {q | ¬ (A q).Basic}.Finite :=
    show ∀ᶠ q in cofinite, (A q).Basic from ha.ae.mono fun q hq => hq ▸ Probe.sph_basic
  convert recu fin.toFinset (fun q hq => fin.mem_toFinset.mp hq) (fun _ => false) using 1
  refine funext fun x => (full p _ ?_).symm
  simp [same]

theorem paired_shell (hρ : ρ.Good) {A B : Panel}
    (ha : A.Good p) (hb : B.Good p) (agree : A.Agree p B)
    (start : ∀ C, Paired ρ (clipped p C A) (clipped p C B)) :
    Paired ρ (A.mult p) (B.mult p) := by
  have bas {q} {x y : Probe q} (hy : Probe.Agree p x y) : y.Basic ↔ x.Basic := by
    cases hy
    · rfl
    · exact iff_of_true (Probe.basic_basic _) (Probe.basic_basic _)
  let P (i : Bool) := if i then B else A
  have good : ∀ i, (P i).Good p := by rintro (_|_) <;> assumption
  have same : ∀ i q, (P i q).Basic ↔ (A q).Basic := by
    rintro (_|_) q
    · rfl
    · exact bas (agree q)
  exact shell hρ P good ha same (fun f => Paired ρ (f false) (f true))
    (fun hu hv h => hu.sub (hv.mul (sphereCost p)) (h false) (h true)) start

theorem traces_shell (hρ : ρ.Good) {P : Panel}
    (h : P.Good p) {Q : Finset Primes} (hf : P.Fresh p Q)
    {u : ℕ} {J : Type} {a b : Panel.Diamonds p u J Q}
    {F L w}
    (start : ∀ C, Traces F L Q ρ w (fun χ => clipped p C (P.tw Q a b χ))) :
    Traces F L Q ρ w (fun χ => (P.tw Q a b χ).mult p) := by
  refine shell hρ _ (h.tw a b hf) h ?_ (Traces F L Q ρ w)
    (fun hu hv h => hu.sub (hv.mul (sphereCost p)) (fun χ e he _ => h χ e he)) start
  intro χ q
  by_cases hq : q ∈ Q
  · rw [Panel.tw_mem _ _ _ _ hq, (hf q hq).2]
    simp
  · rw [Panel.tw_out _ _ _ _ hq]

end
end Pat
end OAI.NumberTheory.Transcendence.Modularity
