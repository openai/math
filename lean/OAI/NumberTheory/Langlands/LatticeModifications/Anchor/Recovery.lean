module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Card
public import OAI.NumberTheory.Langlands.LatticeModifications.Offers
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cast

/-!
# Recovery, scalar API

`Recovery`: in the stated geometric range, there are a width and
a card yielding the anchor bound uniformly for the fleet. Requires
cleared point leases (through a printer).

States recovery literally for arrays (with asymptotic quantifiers),
so also for displacement length (supremum of their attained lengths).
Normalized by unit at index i, not by width unless indicated.

Scores and references allowed.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Anchor
open Filter
variable {a : S.QuakeShape}


variable {b : Banner l a} {K : Set S.clock.Color} {R : ℝ}

variable [GenericKit.{0}] [Serre.Available.{0}]
  {L : LabelKit} {A : RateAtlas L}
namespace Episode

open CategoryTheory.Langlands

variable (e : Episode I l a)

def target (b : Banner l a) (Ω : Plaque S) (j c t η payment : ℝ) : ℝ :=
  max (e.sigma * area Ω * e.fore b (j-c) -
    (e.expect b Ω j t - payment) / (c*t) - e.sigma * η) 0

variable (g : Stage A p I)

abbrev unit := (g.cap e.r e.A).unit

/-- An admissible array on the Quay. -/
structure Accepts (b : Banner l a) (Ω : Plaque S) (t : ℝ) (k : ℕ) (B : ℝ)
    (i : I) (s : Finset (e.r.poses e.A i)) : Prop where
  budget : s.card * (g.cap e.r e.A).mass i ≤ B * e.unit g i
  quay : ∀ x ∈ s, e.r.Quay e.A k i x
  link : ∀ x ∈ s, x.Linked b.x b.z b.w t Ω

/-- Length of the array displacement at price a, on width a. -/
def payment (a : ℝ) (i : I) (s : Finset (e.r.poses e.A i)) : ℝ :=
  rk (s.sup fun x => genRed a ((g.cap e.r e.A).cut i x)) / e.unit g i

/-- Length of evaluation image of stacked rectangles u. -/
def stack {β : Type} [Fintype β] (u : β → g.Slices e.r e.A) (W : ℝ) (i : I) : ℝ :=
  rk (Finset.univ.sup fun j => genRed W (u j i)) / e.unit g i

/-- The raw `contact:recovery` inequality for margin sigma*η on each
array payment. Also an array upper bound by expectation with any
slack. -/
def Recovers (b : Banner l a) (Ω : Plaque S) (j c t η w : ℝ)
    {β : Type} [Fintype β] (u : β → g.Slices e.r e.A) : Prop :=
  ∀ k B, ∀ ε > 0, ∀ᶠ i in e.U.f, ∀ s, e.Accepts g b Ω t k B i s →
    let pay := e.payment g (j*t) i s
    pay ≤ e.expect b Ω j t + ε ∧
    ∀ W > w, (1 - w/W) * e.target b Ω j c t η pay ≤ e.stack g u W i / W

end Episode

variable {n : Bower l a} {m : Mode n} {Ω : Plaque S}

/-- Uniform card property. -/
def Card.Wins (k : Card b m Ω) (f : Fleet A p) (D : Daylight S)
    (K : Set S.clock.Color) (R M j c t η w : ℝ) : Prop :=
  ∀ {I} (e : Episode I l a) (h : e.Valid b K),
    e.Thru b K R D → e.total ≤ M →
    b.Timed m k.H e.U e.r.v →
    ∀ {ι} [Fintype ι] {s : ι → b.Stall e.r.v}, k.Play e.U s →
    ∀ (T : f.Round I) [∀ i, Subsingleton (Eval (T.C i))]
      (P : Printer b (T.stage S) e.r e.X e.Y), P.Offers e.U →
      e.Recovers (T.stage S) b Ω j c t η w (fun i => P.sale h.partition (k.plaint s i))

def Recovery (f : Fleet A p) (l : S.Scope p) (D : Daylight S) : Prop :=
  ∀ {a} {b : Banner l a} {K R}, b.Law K R →
  ∀ {n}, n.Supports b → ∀ (m : Mode n) (Ω : Plaque S),
  ∀ G : Finset (Subgroup l.J), (∀ K ∈ G, IsCompact (K : Set l.J)) →
  ∀ (M : ℝ) {j c t η : ℝ},
    0 < c → c < j → j < b.j → 0 < t → 0 < η →
  ∃ w > c*t, ∃ k : Card b m Ω, k.Spacious G ∧ k.Wins f D K R M j c t η w


def common (D D' : Daylight S) : Daylight S where
  rate l _ x K := min (D.rate l x K) (D'.rate l x K)
  pos _ _ _ _ := lt_min (D.pos ..) (D'.pos ..)

omit [GenericKit] [Serre.Available] in
lemma thru_common {e : Episode I l a} (D D' : Daylight S)
    (hr : 0 ≤ R) :
    e.Thru b K R (common D D') ↔ e.Thru b K R D ∧ e.Thru b K R D' := by
  have fee (Z : Badges) : (common D D').apertureX b.root K R e.r.x Z =
      min (D.apertureX b.root K R e.r.x Z) (D'.apertureX b.root K R e.r.x Z) := by
    have nz : 0 ≤ ∑ x ∈ Z, (e.r.x x).width :=
      Finset.sum_nonneg fun x _ => (e.r.x x).width_pos.le
    simp only [Daylight.apertureX,common,min_mul_of_nonneg _ _ hr,min_mul_of_nonneg _ _ nz]
  constructor
  · intro h
    have L := h.left
    have R := h.right
    rw [fee,le_min_iff] at L R
    exact ⟨⟨L.1,R.1⟩,⟨L.2,R.2⟩⟩
  · rintro ⟨h,k⟩
    constructor
    · rw [fee]
      exact le_min h.left k.left
    · rw [fee]
      exact le_min h.right k.right

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
