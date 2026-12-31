module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holder
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Reduced lamp price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open scoped Ac

open PIT

variable {B : Bench} {p q : Lamp B}

lemma gap_clear {X : p.C} (hc : p.film.Clear X) (A A' : Sb X) :
    p.gap A A' = p.factor * gap A A' := by
  rw [p.gap_def,Sb.gap_eq_rk,Length.rk_incl_seq]
  exact p.film.cost_clear ((hc.quot A'.proj_epic).sub (Sb.incl_monic _))

variable {X : B.N} {u : p.Shade q}

lemma reduced_gap (s : u.Sound) (A A' : p.Cut X) :
    p.gap ((u.reduce X).push A) ((u.reduce X).push A') =
      p.factor * gap A (A' ⊔ p.deep _) := by
  rw [gap_clear (s.kills _), Mor.gap_gc, Mor.pull_push, s.ker]

variable {h : Holder p} (hv : h.Valid) (ha : h.alpha h.width = p.τ)
  (hs : ∀ A : h.c.Cut X, h.sal A)

include hv ha hs

lemma shown_depth : h.showCut (X := X) (Depths.D h.width _) = p.deep _ := by
  rw [← tau_range, ← Mor.push_top, hv.push _ (hs ⊤), ha, hv.top, Mor.push_top]
  rfl


omit ha in
lemma shown_gap (A A' : h.c.Cut X) :
    p.factor * gap (h.showCut A) (h.showCut A') = gap A A' / h.width := by
  unfold gap
  rw [mul_sub, ← hv.inf (hs A) (hs A'), sub_div]
  exact congrArg₂ (· - ·) (hv.length (hs A)) (hv.length (hs _))

lemma reduced_shown_gap (s : u.Sound) (A A' : h.c.Cut X) :
    p.gap ((u.reduce X).push (h.showCut A)) ((u.reduce X).push (h.showCut A')) =
      gap A (A' ⊔ Depths.D h.width _) / h.width := by
  rw [reduced_gap s, ← shown_depth hv ha hs, ← hv.sup (hs _) (hs _), shown_gap hv hs]

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
