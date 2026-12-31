module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury.CandelEnlarge
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Halo
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.TesterBasic

/-!
# Through a wide lamp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury

open scoped Ac
open Supply PIT Emission Filter

private lemma matchesHigh {B : Bench} {p q : Lamp B} {u : p.Shade q}
    (h : u.Sound) {X Y : B.N} (f : Mor X Y) :
    u.Matches (p.deep _ ⊔ (p.eval.map f).range) (q.eval.map f).range := by
  have k := ((h.matches_top X).reduces h).push_p h f
  rw [Mor.push_top,Mor.push_top] at k
  have s := ((h.matches_deep Y).reduces h).sup h k
  rw [bot_sup_eq] at s
  exact s.matches_of_deep_le h le_sup_left

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {x : Costume E S}
  {v : x.View} {p : Lamp x.B} {u : p.Shade (x.lamp v)}

lemma wide_high (h : u.Sound) (r : x.Treasury) (a) {c} (n : c ≠ 0) (A) :
    ((r.torch v).wide u).cut a c false A =
      p.deep _ ⊔ (p.eval.map (r.award a c A)).range := by
  simp only [XP.Torch.wide,torch,Bool.false_eq_true,↓reduceIte,ite_eq_right n]
  exact (matchesHigh h _).symm

lemma Sound.wide_high [Dust.ChartKit] {r : x.Treasury} (hr : r.Sound)
    (hx : x.Ready) (h : u.Sound) {a : S.Record} (ha : a.Sound)
    (c) {A} (t : A ⊆ a.tray.kit.tokens) (k : A.Plain) :
    ((r.torch v).wide u).cut a c false A =
      p.deep _ ⊔ (p.eval.map (r.award a c A)).range := by
  by_cases n : c = 0
  · subst c
    have w : u.Matches (p.deep _ ⊔ (p.eval.map (r.award a 0 A)).range)
        (r.coupon v a 0 A) := matchesHigh h _
    rw [hr.coupon_zero hx v ha t k] at w
    exact (h.matches_top _).trans w.symm
  exact Treasury.wide_high h _ _ n _

end OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury
