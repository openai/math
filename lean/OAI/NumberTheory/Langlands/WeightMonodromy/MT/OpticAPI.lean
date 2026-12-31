module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Charge
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank.Laws
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Model

/-!
# Laws of optics

W3 and W5 over finite samples. We expose the ordinary and **full**
stacked windows here (no cutoff windows needed at the interface).
Always zero-based, at all angles. We give energy only for the binary
sector rule and the special unary pulls here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square EN MeasureTheory

variable {B : Bank} {p : ℕ} [Fact p.Prime] {m : Mode}

/-- Common geometry laws of windows (at floor zero). -/
structure Glass (B : Bank) {A : AL} (k : ℕ) (fit : Image → Prop)
    (W : Image → Em B.geo A) : Prop where
  nonneg {f} : fit f → Em.c B.geo A 0 ≤ W f
  zero : W 0 = Em.c B.geo A 0
  mono {f g} : fit f → fit g → f ≤ᵐ[rays] g → W f ≤ W g
  shade {f q} : fit f → Reg q → (∀ᵐ a ∂ω, 0 ≤ q a) → ∀ z,
    (z ≤ W (fun x => min (f x) (q x.1)) ↔ z ≤ W f ∧ z ≤ B.shade A q)
  inf {f g} : fit f → fit g → fit (f ⊔ g) → ∀ z, (z ≤ W (f ⊓ g) ↔ z ≤ W f ∧ z ≤ W g)
  sup {f g} : fit f → fit g → fit (f ⊔ g) → ∀ z, (W (f ⊔ g) ≤ z ↔ W f ≤ z ∧ W g ≤ z)
  lon_eq {f} : fit f → lon (W f).state = k * ∫ x, f x ∂rays
  dist_sq {f g} : fit f → fit g → fit (f ⊔ g) →
    dist (W f) (W g) ^ 2 = k * ∫ x, (f x - g x)^2 ∂rays
  peel_iff {f t} : fit f → 0 ≤ t → ∀ {X : L} (x : State B.geo X) (v),
    (Sees (W (peel t f)) x v ↔ Sees (Em.c B.geo A 0) x v ∧ Sees (W f) (warm x t) v)

/-- Binary product rule at a window on a finite ring. -/
def Multiply (B : Bank) {R : Type} [CommRing R] [Finite R] (fit : Image → Prop)
    (W : Image → Probe B R) : Prop :=
  ∀ {f g h s t}, fit f → fit g → fit h → Charge s t f g h →
    ∀ M : Model B, ∀ x y : Ω → R, M.TypeOn s x → M.TypeOn t y →
      M.Read (W f) x → M.Read (W g) y → M.Read (W h) (x * y)

namespace Optic

open ArithmeticGeometry.Langlands

structure Laws (O : Optic B p m) : Prop where
  glass_plain {n} (A : Sample p n) : Glass B 1 (OFit m A) (O.plain A)

  /-- Change of sample and precision. -/
  plain_reduce {j n} (h : j ≤ n) (A : Sample p n) (C : Sample p j) (r : A → C)
      (hr : ∀ x, C.embed (r x) = Ball.reduce p h (A.embed x)) {f} :
      OFit m A f → OFit m C f →
      Pulls (O.plain A f) (O.plain C f) r

  plain_frob {n} (hn : n ≤ 1) (A : Sample p n) (j : ℕ) {f} :
      OFit m A f →
      Pulls (O.plain A (slide (j * Real.log p) f)) (O.plain A f)
        (fun x : A => x^(p^j))

  plain_spend {n} (A : Sample p n) (c : A) (a : Whole p) (d : ℝ)
      (ha : Ball.proj p n a = A.embed c) (hd : Depth p a d)
      {f} (hf : OFit m A f) :
      Pulls (O.plain A (spend m p d f)) (O.plain A f) (fun x : A => c * x)

  plain_product {n} (A : Sample p n) : Multiply B (OFit m A) (O.plain A)

  glass_stack (A : Sample p 1) (l : ℕ) : Glass B l (WFit m A l) (O.stack A l)

  stack_incl {A C : Sample p 1} (h : A ≤ C) (l : ℕ) {f} :
      WFit m A l f →
      Pulls (O.stack A l f) (O.stack C l f) (Stack.map p l (Sample.incl h))

  stack_trunc (A : Sample p 1) {k l} (h : k ≤ l) {f} :
      WFit m A l f →
      Sees (O.stack A k f) (O.stack A l f).state (Stack.trunc h)

  stack_head (A : Sample p 1) {f} :
      WFit m A 1 f →
      Pulls (O.stack A 1 f) (O.plain A f) (Stack.head Nat.zero_lt_one)

  stack_shift (A : Sample p 1) {k l} (h : k ≤ l) {f} :
      WFit m A l f →
      Pulls (O.stack A k (slide (-((l-k : ℕ) * Real.log p)) f)) (O.stack A l f)
        (Stack.shift h)

  stack_thicken (A : Sample p 1) {k l} (h : k ≤ l) {f} :
      WFit m A l f →
      Pulls (O.stack A k f) (O.stack A l f) (Stack.thicken h)

  stack_frob (A : Sample p 1) (l j : ℕ) {f} :
      WFit m A l f →
      Pulls (O.stack A l (slide (j * Real.log p) f)) (O.stack A l f)
        (Stack.map p l (iterateFrobenius A p j))

  stack_stable (A : Sample p 1) (l : ℕ) (c : Stack p l A) {f} :
      WFit m A l f →
      Sees (O.stack A l f) (O.stack A l f).state (fun x : Stack p l A => c * x)

  stack_spend (A : Sample p 1) (l : ℕ) (c : A) (a : Whole p) (d : ℝ)
      (ha : Ball.proj p 1 a = A.embed c) (hd : Depth p a d)
      {f} (hf : WFit m A l f) :
      Pulls (O.stack A l (spend m p d f)) (O.stack A l f)
        (fun x : Stack p l A => Stack.teich p l c * x)

  stack_product (A : Sample p 1) (l : ℕ) : Multiply B (WFit m A l) (O.stack A l)

  stack_ghost {l j} (hl : 0 < l) (hj : l ≤ j)
      (A : Sample p 1) (C : Sample p l) (r : Stack p l A → C)
      (hr : ∀ x, C.embed (r x) = Stack.ghost hl hj (Stack.map p l A.embed x))
      {f} (hf : OFit m C f) (hg : WFit m A l (slide (j * Real.log p) f)) :
      Sees (O.plain C f) (O.stack A l (slide (j * Real.log p) f)).state r

class OK (O : Optic B p m) : Prop where
  out : O.Laws

lemma laws (O : Optic B p m) [OK O] : O.Laws := OK.out

end Optic

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
