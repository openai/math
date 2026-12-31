module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Grid
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.TrialLattice

/-!
# Computing arbitrary trials from grids

For each input, we can use either system. When given a reading of
an ambient extending both systems, compute scaled length at such
inputs from the mass and a grid colength.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open Combinatorics.Langlands
open PPTerm

variable {C : Ac.{0}} [Tensor C] {X Y : C}
    {S H V : WireSys C} {W : C → Type} {I : Type}

private def project (x : ∀ {Z}, W Z → H.pred Z ⊕ V.pred Z) (a : I → ℝ) :
    Tile W Y ⊕ I → Grid (H.pred Y) (V.pred Y)
  | .inl .bot => .row ⊥
  | .inl (.top i) => .row (H.map i.f ⊤)
  | .inl (.var i w) =>
    Sum.elim (fun h => .row (H.map i.f h)) (fun v => .col (V.map i.f v)) (x w)
  | .inr k => .mark (a k)

public theorem trial_of_grid (t : PPTrial W I X)
    (x : ∀ {Z}, W Z → H.pred Z ⊕ V.pred Z) (a : I → ℝ) :
    ∃ (Y : C) (e : LatExpr (Grid (H.pred Y) (V.pred Y))),
      ∀ {S : WireSys C} (h : H.Emb S) (v : V.Emb S)
        (p : WinRead S) {m s : ℝ}, p.Good (m*s) → 0 < m →
        p.val t (fun w => Sum.elim h.app v.app (x w)) (fun k => m * a k) / m =
          max s 0 * H.mass Y - p.voids m e h.app v.app := by
  obtain ⟨Y,j,c,hc⟩ := t.exists_trial_lattice
  let e := c.map (project x a)
  refine ⟨Y, e, ?_⟩
  intro S h v p m s good hm
  let hx {Z} (w : W Z) := Sum.elim h.app v.app (x w)
  let ma k := p.mark (m * a k)
  have eq : e.eval (p.cell m h.app v.app) = p.map j.f (p.trial t hx (fun k => m * a k)) := by
    refine Eq.trans ?_ (hc good.obs.toSpMap hx ma).symm
    unfold e
    rw [LatExpr.eval_map]
    refine congrArg _ (funext ?_)
    rintro ((_|i|⟨i,w⟩)|k)
    · simp [project, Tile.atVar, cell, Good.obs]
    · simp [project, Tile.atVar, cell, Good.obs]
    · rw [project]
      simp only [Sum.elim_inl,Tile.atVar,hx]
      cases x w <;> simp [cell, Good.obs]
    · rfl
  have len (u : p.pred X) : rk (p.map j.f u) = rk u := j.length p.len _
  rw [val, voids, eq, gap, top_inf_eq, good.rk_top, len,
    ← h.mass_eq, ← mul_zero m, ← mul_max_of_nonneg _ _ hm.le, mul_assoc,
    sub_div, mul_div_cancel_left₀ _ hm.ne', mul_zero, sub_sub_cancel]

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
