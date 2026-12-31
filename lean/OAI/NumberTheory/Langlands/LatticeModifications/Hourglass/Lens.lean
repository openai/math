module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Bulb

/-!
# The five contexts of a fastest comparison

A denotes the **whole** word (physical context + tested term).
Given its fastest paid badge β, may append further plain word M,
with combined fastest χ; then append gap belt; compare each such
expanded context to one replacing β by a single bead of the belt
(with *no* M). Thus comparisons link A with and without M via the
shared beaded versions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

section
variable (S : Scheme) (d : Draft)

/- In the intended application, M will be ∅ or a marker. -/
def start (A M : Tokens) : Cell Badge :=
  S.cell d (A ∪ M)

def wide (b : Belt) (A M : Tokens) : Cell Badge :=
  ⟨(start S d A M).A ∪ b.all, (start S d A M).G⟩

def beaded (b : Belt) (β : Badge) (A : Tokens) (j : Fin b.n) : Cell Badge :=
  ⟨insert (b.bead j) ((S.base d A).erase β), S.dust d A⟩

/-- Increments to wide word from start or beaded. -/
def push (b : Belt) : Cell Badge := ⟨b.all, ∅⟩

def pull (b : Belt) (β : Badge) (M : Tokens) (j : Fin b.n) : Cell Badge :=
  ⟨insert β (S.base d M ∪ (b.all.erase (b.bead j))), ∅⟩

def Lit (A : Tokens) : Prop := ∀ t ∈ A, S.tone t.addr.lane = .literal

end

def Belt.copies (b : Belt) (r : RateCard) (χ : Badge) (j : Fin b.n) : ℕ :=
  ⌊r.rate χ / (b.n * r.rate (b.bead j))⌋₊

/-- Eligibility on the tray, entirely independent of the sections or costs. -/
structure Case (S : Scheme) (d : Draft) (T : Tray) (R : ℝ)
    (b : Belt) (β χ : Badge) (A M : Tokens) : Prop where
  belt : Slack S d T b β
  word : A ∪ M ⊆ T.kit.tokens
  literal : Lit S (A ∪ M)
  disj : Disjoint A M
  plain : M.Plain
  nil : M.width = 0
  lower : 8 * mesh d.n ≤ A.width S.col
  upper : A.widthR S.col ≤ R
  original : First T (S.base d A) β
  combined : First T (S.base d (A ∪ M)) χ

section
variable (S : Scheme) (d : Draft) (T : Tray) (R : ℝ)

variable {N : Ac.{0}} [Tensor N]
    (w : Weave N Badge) (r : RateCard) (c : Cost N)
    (vol : (Col → ℝ) → ℝ) (ε : ℝ)

def Sized (z : Cell Badge) (x : Badge) (A : Tokens) : Prop :=
  |c.rank (w.v z) / r.rate x - vol A.widthR| ≤ ε

structure Chart (b : Belt) (β χ : Badge) (A M : Tokens) : Prop where
  n_pos : 0 < b.n
  ratio : (∑ j, r.rate (b.bead j)) ≤ ε * r.rate χ
  start_size : Sized w r c vol ε (start S d A M) χ A
  wide_size : Sized w r c vol ε (wide S d b A M) χ A
  beaded_size : ∀ j, Sized w r c vol ε (beaded S d b β A j) (b.bead j) A
  single : Insert.Single c (w.mult (start S d A M) (push b) (wide S d b A M))
    none (ε * r.rate χ)
  row : Insert.Row c (fun j =>
      w.mult (beaded S d b β A j) (pull S d b β M j) (wide S d b A M))
    (b.copies r χ) none (ε * r.rate χ)

def Scan : Prop :=
  ∀ ⦃b β χ A M⦄, Case S d T R b β χ A M →
    Chart S d w r c vol ε b β χ A M

end

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
