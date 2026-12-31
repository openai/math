module

public import OAI.NumberTheory.Langlands.LatticeModifications.Matrix
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesCross

/-! # Matrix specification of the crossing -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type}
  [BM (Space k)] [Biv (Space k)]

open Step

namespace Corr

def swap2 (x y : Step n E) : Idxs [x,y] ≃ Idxs [y,x] :=
  (Idxs.join [x] [y]).symm.trans ((Equiv.prodComm _ _).trans (Idxs.join [y] [x]))

def swapIdx (A : List (Step n E)) (x y : Step n E) (B : List (Step n E)) :
    Idxs (A ++ x::y::B) ≃ Idxs (A ++ y::x::B) :=
  let e : Idxs (x::y::B) ≃ Idxs (y::x::B) :=
    (Idxs.join [x,y] B).symm.trans
      (((swap2 x y).prodCongr (.refl _)).trans (Idxs.join [y,x] B))
  (Idxs.join A (x::y::B)).symm.trans
    (((Equiv.refl _).prodCongr e).trans (Idxs.join A (y::x::B)))

variable (A : List (Step n E)) (x y : Step n E) (B : List (Step n E))

lemma swapIdx_join (a : Idxs A) (ij : Idxs [x,y]) (b : Idxs B) :
    swapIdx A x y B (Idxs.join A (x::y::B) (a, Idxs.join [x,y] B (ij,b))) =
      Idxs.join A (y::x::B) (a, Idxs.join [y,x] B (swap2 x y ij,b)) := by
  simp [swapIdx]

lemma swap2_join (i : Idxs [x]) (j : Idxs [y]) :
    swap2 x y (Idxs.join [x] [y] (i,j)) = Idxs.join [y] [x] (j,i) := by
  simp [swap2]

end Corr
open Corr

variable [CorrMatrix p k n E] [Crossing p k n E]

variable (p k n E) in
class CrossingLaws : Prop where
  bare_degree {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1) :
    (bare p k x y).HasDegree 0
  loc_bare {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1) (a : Idxs [x,y]) (b) :
    loc (bare p k x y) b a = if b = swap2 x y a then 1 else 0

namespace Corr

export CrossingLaws (bare_degree loc_bare)

variable [CrossingLaws p k n E] (A : List (Step n E)) {x y : Step n E}
  (B : List (Step n E)) (hx : x.rank = 1) (hy : y.rank = 1)

include hx hy
lemma cross_degree : (cross p k A x y B).HasDegree 0 :=
  left_degree (right_degree (bare_degree hx hy))

variable [ChainOrientation p k n E] [CorrMatrixLaws p k n E]
lemma loc_cross (a : Idxs (A ++ x::y::B)) (b) :
    loc (cross p k A x y B) b a = if b = swapIdx A x y B a then 1 else 0 := by
  obtain ⟨⟨i,s⟩,rfl⟩ := (Idxs.join A (x::y::B)).surjective a
  obtain ⟨⟨j,t⟩,rfl⟩ := (Idxs.join A (y::x::B)).surjective b
  obtain ⟨⟨u,f⟩,rfl⟩ := (Idxs.join [x,y] B).surjective s
  obtain ⟨⟨v,g⟩,rfl⟩ := (Idxs.join [y,x] B).surjective t
  erw [cross, loc_left (right_degree (bare_degree hx hy)), loc_right (bare_degree hx hy),
    loc_bare hx hy, swapIdx_join]
  simp

  by_cases h : j = i <;> by_cases e : g = f <;> simp [h,e]

end OAI.NumberTheory.Langlands.LatticeModifications.Corr
