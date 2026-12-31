module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee.Warm
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Qualification of ordinary challengers

Replace each word of a warm packet with an ordinary subword.
Need only check that it keeps the marker and approaches the width
(on the palette). Indeed e.g. spare use and mass are automatic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee

open scoped Ac

open PIT FullTest Supply Filter

set_option autoImplicit false

variable {I : Type} {M : Machine I}
variable {s : Station I} {y : Qty} {b : Bool} {m : I → Marker}
variable {a q : Batch M.N}

/-- Challenge with an ordinary splitting (yearwise replacement).
`splits` is the `FairCut.Splits` condition. -/
theorem Warm.challenger (h : Warm s b y m q)
    (splits : ∀ᶠ i in s.U.f, ∃ e : (a i).idx ≃ (q i).idx, ∀ j,
      word ((a i).term j) ⊆ word ((q i).term (e j)) ∧
      ((a i).term j).aux = ((q i).term (e j)).aux)
    (ordinary : ∀ᶠ i in s.U.f, ∀ j,
      let t := (a i).term j
      deg (word t) = t.g ∧ (word t).Plain ∧
      (m i).word ⊆ word t ∧ s.F.supports (word t).width)
    (widths : ∀ c ε, 0 < ε → ∀ᶠ i in s.U.f, ∀ j,
      |(word ((a i).term j)).widthR c - y c| < ε)
    (strict : b = false → ∀ᶠ i in s.U.f, ∀ j, y ≤ (word ((a i).term j)).width) :
    Warm s b y m a := by
  have sub : ∀ᶠ i in s.U.f, a.use i ⊆ q.use i := by
    filter_upwards [splits] with i ⟨e,k⟩
    intro t ht
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_biUnion.mpr ⟨e j,Finset.mem_univ _,(k j).1 hj⟩
  refine { h with
    allowed := h.allowed.mono sub
    spare := h.spare.mono sub
    widths := widths
    strict := strict
    terms := ?_
    mass := ?_ }
  · filter_upwards [splits,ordinary,h.terms] with i ⟨e,k⟩ hai hqi
    intro j
    obtain ⟨v,p,m,f⟩ := hai j
    exact ⟨v,f,p.nonneg,(hqi (e j)).2.2.2.mono (k j).1 m⟩
  · obtain ⟨R,u⟩ := h.mass
    refine ⟨R,?_⟩
    filter_upwards [splits,u] with i ⟨e,k⟩ ui
    have : weight M a i = weight M q i :=
      Fintype.sum_equiv e _ _ fun j => congrArg _ (k j).2
    rwa [this]

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee
