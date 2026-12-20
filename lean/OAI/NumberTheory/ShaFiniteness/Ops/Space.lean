module

public import OAI.NumberTheory.ShaFiniteness.Ops.Site
public import OAI.NumberTheory.ShaFiniteness.Flags.Rename

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Ops

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable [FlagTheory.{1}]
variable {V B : Type} [Fintype V] {w : V → ℝ}

/-- Limit relation for evaluating terms pointwise along an ultrafilter,
including the atoms at the same chamber tuples in each space. -/
structure Transfer (u : Filter ℕ) (s : ℕ → Site w B) (t : Site w B) where
  budget (b : B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in u, t.budget b ≤ (s n).budget b + ε
  Rel : ((n : ℕ) → (s n).X) → t.X → Prop
  atom (c : V → Chamber) : Rel (fun n => (s n).atom c) (t.atom c)
  zero : Rel (fun _ => 0) 0
  shift {X x} : Rel X x → ∀ a, Rel (fun n => shift (X n) a) (shift x a)
  dil {X x} : Rel X x → ∀ a, Rel (fun n => dil a (X n)) (dil a x)

  sup {X x Y y} : Rel X x → Rel Y y → Rel (fun n => X n ⊔ Y n) (x ⊔ y)
  inf {X x Y y} : Rel X x → Rel Y y → Rel (fun n => X n ⊓ Y n) (x ⊓ y)
  trace {X x} : Rel X x → Tendsto (fun n => len (X n)) u (𝓝 (len x))
  size_limit {X x} : Rel X x → Tendsto (fun n => size (X n)) u (𝓝 (size x))

/-- Comparison to a pair of sites after grading. A chosen cut `H`
will be an arbitrary threshold cut of the twisting price `l`. -/
structure Comparison (s : Site w B) (t : Bool → Site w B)
    (l : s.X) (H : s.L) where
  wt : Bool → ℝ
  pos (i) : 0 < wt i
  sum_one : ∑ i, wt i = 1
  budget (b) : ∑ i, wt i * (t i).budget b ≤ s.budget b
  g (i : Bool) : s.X → (t i).X
  mono (i) : Monotone (g i)
  zero (i) : g i 0 = 0
  g_shift (i) (x) (a) : g i (shift x a) = shift (g i x) a
  g_dil (i) (x) (a) : g i (dil a x) = dil a (g i x)
  g_len (x) : ∑ i, wt i * len (g i x) = len x
  g_size (x) : ∑ i, wt i * size (g i x) ^ 2 = size x ^ 2
  conditional (x) : pair (indic H) x = len H * len (g true x)
  /-- Tests against the outputs' priced atoms see no part of `l`
  (variant used to bound the change of energy under comparison). -/
  upper (x) (c : V → Chamber) :
    pair l x ≤ size l * √(∑ i, wt i * dist (g i x) ((t i).atom c) ^ 2)

def readdr (e : ℕ ↪ ℕ) (c : V → Chamber) : V → Chamber :=
  fun v => (c v).rename e

namespace Comparison

variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}

/-- Pairing surplus against graded atom. -/
def surplus (f : Comparison s t l H) (e : ℕ ↪ ℕ) (c : V → Chamber) : ℝ :=
  let x := s.atom (readdr e c)
  (∑ i, f.wt i * pair ((t i).atom c) (f.g i x)) - size x ^ 2

/-- Twist by a chamber tuple at main prime. -/
structure Main (f : Comparison s t l H) (e : ℕ ↪ ℕ) (d : V → Chamber) : Prop where
  lower (c : V → Chamber) :
    -pair l (s.atom (readdr e c)) ≤ f.surplus e c
  energy (c : V → Chamber) :
    size (s.price (fun v => cadd (s.meter.eval (readdr e c v)) (s.meter.eval (d v)))) ^ 2 ≤
      (∑ i, f.wt i * size ((t i).atom c) ^ 2) + size l ^ 2

/-- Twist by a diagonal tuple at auxiliary prime. -/
structure Auxiliary (f : Comparison s t l H) (e : ℕ ↪ ℕ) (x : s.X) : Prop where
  lower (c : V → Chamber) :
    pair x (s.atom (readdr e c)) - pair l (s.atom (readdr e c)) ≤ f.surplus e c

end Comparison

/-- Stability under compactness and twists, on indexing set `M`. -/
structure Space {M : Type*} (s : M → Site w B) : Prop where
  compact :
    ∃ need : Set B, need.Countable ∧ ∀ m : ℕ → M,
      (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
        (s (m n)).budget b ≤ C) →
      ∃ m' : M, Nonempty (Transfer (Filter.hyperfilter ℕ : Filter ℕ) (s ∘ m) (s m'))
  main (m : M) (e : ℕ ↪ ℕ) (d : V → Chamber)
      (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    let l := (s m).atom d
    ∃ m' : Bool → M, ∃ f : Comparison (s m) (s ∘ m') l (cut l r), f.Main e d
  auxiliary (m : M) (e : ℕ ↪ ℕ) (x : (s m).X)
      (hx : (s m).Term (Set.range e)ᶜ x) (r : ℝ) :
    let l := (s m).aux x
    ∃ m' : Bool → M, ∃ f : Comparison (s m) (s ∘ m') l (cut l r), f.Auxiliary e x

end OAI.NumberTheory.ShaFiniteness.Ops
