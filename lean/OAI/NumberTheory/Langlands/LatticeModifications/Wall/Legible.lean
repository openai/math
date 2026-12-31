module

public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Bounded

/-!
# Legend single-reel laws
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Filter Mint

variable {R : Roster} {S : Shape R} {q r : Eon} {a b : ℕ}

namespace Eon.Valid

variable (lo : q.Valid S a) (hi : r.Valid S b) (i : R.I)

/-- A palette leg respecting support laxly and with badge-compatible readings.
The age bounds themselves do not belong here. -/
structure Letter (j : R.JAll) {α β : Type} (c : β → Option α) where
  leg : (hi.reed i β).Map (lo.reed i α)
  sub : ptMap leg.f ⁻¹' lo.band i α ⊆ hi.band i β
  link {A : R.Alg} [PerfectRing A R.p] (hA : IsField A)
    (p : (hi.reed i β).Y A) (x : Badge S A)
    (over : x.low _ = (hi.reed i β).base.app p) :
    lo.Link hi i j c (leg.f.app p) p x x

variable [ReelBase R]

def Letter.map {lo hi i} {j : R.JAll} {α β : Type} [Finite α] [Finite β]
    {c : β → Option α} (d : Letter (S := S) (q := q) (r := r)
      (a := a) (b := b) lo hi i j c) :
    (hi.node i β).Map (lo.node i α) := ⟨_,d.leg.eqv.map,d.sub⟩

end Eon.Valid

variable [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]

variable (R) in
class ReelLegible : Prop where
  legend_degree {S : Shape R} {q : Eon} {a} (h : q.Valid S a)
    (i : R.I) (e : (S.profile i).Aux → ℕ)
    {x : S.Scroll i a} {n} (hx : x.HasDegree n) :
    EO.HasDegree (h.legend i e x)
      (n + (wordDim (S.profile i).word : ℤ) + (∑ u, e u : ℕ))
  legend_zero {S : Shape R} {q : Eon} {a} (h : q.Valid S a)
    (i : R.I) {e : (S.profile i).Aux → ℕ} {u} (he : (S.profile i).dim u < e u)
    (x : S.Scroll i a) : h.legend i e x = 0
  recolor_mix {S : Shape R} {q : Eon} {a} (h : q.Valid S a) (i : R.I)
    {c d e : Bool → Option Unit}
    (cd : c false = d false) (ce : c true = e true)
    (dz : d true = none) (ez : e false = none) (x) :
    (h.recolor i c).pull x = (h.recolor i d).pull x + (h.recolor i e).pull x
  legend_step {S : Shape R} {q r : Eon} {a}
    (lo : q.Valid S a) (hi : r.Valid S a) (le : q ≤ r)
    (i : R.I) (e : (S.profile i).Aux → ℕ) (x : S.Scroll i a) :
    (lo.step hi le i Unit).pull (lo.legend i e x) = hi.legend i e x
  exists_letter {S : Shape R} {q : Eon} {a b} (lo : q.Valid S a)
    (i : R.I) (j : R.JAll) (hj : (j i).Allows a b) :
    ∀ᶠ r : Eon in atTop, ∀ hi : r.Valid S b,
      ∃ d : lo.Letter hi i j (α := Unit) some,
        ∀ (e : (S.profile i).Aux → ℕ) (x : S.Scroll i a),
          d.map.pull (lo.legend i e x) =
            hi.legend i e (x.post (bounded.translate _ hj) rfl)

namespace Eon.Valid

alias legend_degree := ReelLegible.legend_degree
alias legend_zero := ReelLegible.legend_zero
alias recolor_mix := ReelLegible.recolor_mix
alias legend_step := ReelLegible.legend_step
alias exists_letter := ReelLegible.exists_letter

end Eon.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
