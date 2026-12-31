module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Fixture.Poise
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Reprint

/-!
# Plain bank
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


namespace Factory
open Fixture _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {N : Ac.{0}} [Tensor N] {T : Tray} {F : Face}
  {r : RateCard} {w : Weave N Badge} {c : Cost N} {j : Job}
variable {A X B Y C : Tokens} {m n : Marker}

variable {b : Bank}

variable (h : Factory T F r w c j) (g : Fixture T F j b A C m)
include h g

lemma bank_shelf (p : A.Plain) :
    (T.shelf F).Bank (T.base (A ∪ C))
      (fun i => T.base (A ∪ b.word i)) (fun i => T.base (C \ b.word i)) where
  total := h.multi g.total (p.union g.plain)
  left i := h.multi (g.left i) (lp _ p)
  right i := h.multi (g.right i) (g.rp i)
  cat i := h.names.takes_base.cat (g.cat i) g.total.valid
  lags i := lags (g.right i) (g.rp i) (g.left i).fits (lp _ p) (g.lag i)
  privateMax _ s i := g.first_pay i p s
  same i := g.same i p

lemma print_easy (p : A.Plain) (t : Option ℝ)
    (o : (t = none ∧ ∀ i, Balanced (T.base (C \ b.word i))) ∨
      (t = some (j.η * r.scale.unit m) ∧ Margin F j.d C)) :
    Printed c (T.weaveBook w) r.scale b A C m t j.e := by
  have P := p.union g.plain
  have u := h.unit g.total P
  have y i := h.unit (g.left i) (lp _ p)
  have n : b.copies r.scale m = fun i =>
      r.copies (T.base (A ∪ C)) (T.base (A ∪ b.word i)) b.n := by
    funext i; rw [RateCard.copies,u,y]; rfl
  rw [Printed,n,←u]
  intro _ _
  refine wrap_row h.meter
    (fun i => h.stock.wrap h.names (g.cat i) g.total.valid P)
    (h.swivel.bank g.count _ _ _ (h.bank_shelf g p) (h.up g.total P) t ?_)
  rcases o with k | ⟨rfl,m⟩
  · exact Or.inl k
  · exact Or.inr ⟨by rw [u],fun i => h.fat (g.right i) (g.rp i) (g.margin i m)⟩

lemma print_plain [RotorKit.{0,0}] (p : A.Plain) (t : Option ℝ)
    (o : t = none ∨ (t = some (j.η * r.scale.unit m) ∧ Margin F j.d C)) :
    Printed c (T.weaveBook w) r.scale b A C m t (2*j.e) := by
  rcases o with rfl | o
  swap
  · intro _ _; exact Printed.mono (h.print_easy g p t (Or.inr o)) (by linarith [j.epos])
  let D := badgeCore m b

  have a : Printed c (T.weaveBook w) r.scale b A D m none j.e :=
    h.print_easy g.core p none (Or.inl ⟨rfl,g.poise⟩)
  have k := lift_cat_right g.core_sub g.disj
  obtain ⟨v,r,l⟩ := h.push g.core.total g.total k (Or.inr (p.union g.plain))
  have valid := h.sonde.studio.valid
  have y i : CatWords (D \ b.word i) (C \ D) (C \ b.word i) :=
    deg_cat (by rw [deg_sd (g.core.word_sub i),deg_sd g.core_sub,deg_sd (g.word_sub i)]; abel)
  intro _ _
  exact right_row h.hw
    (fun i => Right.book valid (g.core.cat i) k (y i) g.total.valid v) r a
    (by linarith only [l])

end Factory
end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
