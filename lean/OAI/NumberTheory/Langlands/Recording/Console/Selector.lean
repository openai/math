module

public import OAI.NumberTheory.Langlands.Recording.Console.Cue.Signal
public import OAI.NumberTheory.Langlands.Recording.Console.Capture

/-! Selectors and Read assembly. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {X Y A X' Y' A' W : Room I C} [Abel C] [Measured C]
    {N k : ℕ}

open Cue

private theorem read {R : A.Relations} {η : ℝ} (h : A.DyTest R η N k) :
    ∃ (X Y : Room I C) (u : Cue X Y A), u.Snug N k ∧
      ∀ i j, (len C).sbDist (R i j) (u.report i j) ≤ η * len C (A.pair i j) := by
  obtain ⟨X,Y,g,p,q,c,d,t,r,s,l⟩ := h
  exact ⟨X,Y,⟨g,p,q⟩,⟨⟨t,dy_sum r,dy_sum s⟩,c,d⟩,l⟩

section

variable [TensorMeasured C] [QLinear C] [Flex C]
    {m : Motion I C} {L ε w δ η : ℝ}

theorem selectors (h : Signal L ε w N) (hL : 0 ≤ L)
    (z : Play m L δ A) (low : (k+1 : ℝ)*δ ≤ w) (nonneg : 0 ≤ η)
    {F : Type} [Finite F] {R : F → A.Relations}
    (tests : ∀ i, A.DyTest (R i) η N k) :
    ∃ b : A.Boost, b.extra.Pos ∧ ∀ i, ∃ p q : b.target.End,
      m.shear _ p ≤ ε + 10 * L * √η ∧ m.shear _ q ≤ ε + 10 * L * √η ∧
      b.target.Selects (b.relation (R i)) p q := by
  choose X Y u s t using fun i => read (tests i)
  obtain ⟨W,B,a,pos,ready⟩ := h.group z low s
  refine ⟨a.boost,pos,fun i => ?_⟩
  obtain ⟨D,E,x,y,r,sel,cp,cq⟩ := ready i
  have near (l j) : (len C).sbDist (a.boost.relation (R i) l j)
      (((u i).patch x y a).report l j) ≤ η * len C (B.pair l j) := by
    rw [← a.report]
    exact a.loss _ _ _ _ (t i l j)
  obtain ⟨p,q,v,g,st⟩ := (z.patch a pos).correct nonneg cp cq sel.selects near
  have b : ε + L * √η ≤ ε + 10 * L * √η := by
    gcongr; linarith
  exact ⟨p,q,v.trans b,g.trans b,st⟩

end

theorem hasDy [HasMixer] : HasDy where
  controlled _ _ h _ pos _ _ := Play.controlled ⟨h,pos⟩
  selector_family L ε hL he N := by
    obtain ⟨w,p,h⟩ := signal L he N
    refine ⟨w,p,?_⟩
    intro I _ C _ _ _ _ _ _ m δ k _ low g A F _ R η s n
    exact selectors h hL ⟨g,s⟩ low n
  selector L ε hL he N := by
    obtain ⟨w,p,h⟩ := signal L he N
    refine ⟨w,p,?_⟩
    intro I _ C _ _ _ _ _ _ m δ k _ low g A R η s n t
    obtain ⟨b,r,h'⟩ := selectors h hL ⟨g,s⟩ low n
      (R := fun _ : Unit => R) (fun _ => t)
    obtain ⟨p,q,a⟩ := h' ()
    exact ⟨b,p,q,r,a⟩

end OAI.NumberTheory.Langlands.Recording.Console
