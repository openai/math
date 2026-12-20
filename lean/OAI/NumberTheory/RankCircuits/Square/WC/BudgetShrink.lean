/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

open scoped HX.Sizes
set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G σ : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  [C.Compact] [W.Graded]
  {X Y : C.Obj} {X' Y' X₀ Y₀ : HPrime → H.Obj}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'}
  {a₀ : W.Bundle X X₀} {b₀ : W.Bundle Y Y₀}
  {i : ∀ p, X₀ p ⟶ₕ X' p} {j : ∀ p, Y₀ p ⟶ₕ Y' p}
  {s : Scale}

theorem Shrink.fee_mod (h : a.Shrink a₀ i s) (U : X.Sub) :
    t.r.Mod (a.fee i U) := by
  have n := a.fee_nonneg a₀.legal_hot h.legal_i U
  have e := h.fee_top_sub U
  have l : 0 ≤ a.fee i ⊤ - a.fee i U := by rw [e]; exact rebate_nonneg ..
  rtrop [h.le,h.volume]

theorem Shrink.damage_mod (h : a.Shrink a₀ i s) (k : b.Shrink b₀ j s) (f : X ⟶ₕ Y) :
    t.r.Mod (Scale.sumOn t.pays (a.damage b i j f)) := by
  have e : Scale.sumOn t.pays (a.damage b i j f) =
      (a ×ᵥ b).fee (fun p => (i p).prod (j p)) f.graph - a.fee i ⊤ :=
    Scale.sumOn_sub t.pays ((h.prod k).legal_wear_p _) (h.legal_wear_p _)
  rw [e]
  rtrop -triggers only [(h.prod k).fee_mod f.graph,h.fee_mod ⊤,t.gaps]

theorem Shrink.budget_iff (h : a.Shrink a₀ i s) (k : b.Shrink b₀ j s)
    (f : X ⟶ₕ Y) {c : ℝˢ} (hc : t.r.Mod c) (le : σ ≤ s) :
    a₀.Budget σ b₀ f (c + Scale.sumOn t.pays (a.damage b i j f)) ↔
      a.Budget σ b f c := by
  constructor
  · intro q
    have pf := (h.mod_pole k f).mp (q.afford (by trop -triggers only [hc,h.damage_mod k f]))
    rtrop -triggers only [q,h.pole_change k f pf,t.gaps,le]
  · intro q
    rtrop -triggers only [q,h.pole_change k f (q.afford hc),t.gaps,le]

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
