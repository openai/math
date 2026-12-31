module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Warp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Grid
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowFlat
public import OAI.NumberTheory.Langlands.WireSys.Image
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.FlatRead
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTransport
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.GridTrial

/-! # Grid criterion for scaled comparison. -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open Combinatorics.Langlands

variable {C : Ac.{0}} [Tensor C] {S T V : WireSys C}

theorem grid_warp {p : ℝ → WinRead S} {q : ℝ → WinRead T}
    (hp : ∀ s, (p s).Good s) (hq : ∀ s, (q s).Good s)
    (f : S.Emb T) {r : ℝ} (hr : 0 < r)
    (H : S.Sub) (k : V.Emb S)
    (dense : ∀ s, FlatDense H k.range (fun m => m.Flat (p s).sp))
    (eq : ∀ (s : ℝ) {X α β} (t : LatExpr (Grid α β))
      (h : α → S.pred X) (v : β → V.pred X), (∀ a, H.mem (h a)) →
      (q (r*s)).voids r t (fun a => f (h a)) (fun b => f (k (v b))) =
      (p s).voids 1 t h (fun b => k (v b))) :
    Warp p q f.app r := by
  refine ⟨hr, ?_⟩
  intro s X W I t x a
  obtain ⟨u,hu,hv⟩ := ((hq (r*s)).via f).respeed r hr
  have g : GenSame (p s) u H k.range := by
    intro Y t
    have (Z) (w : Gens H k.range Z) :
        ∃ z : H.sys.pred Z ⊕ V.pred Z, Sum.elim H.incl.app k.app z = w.1 := by
      rcases w with ⟨w,hw | hw⟩
      · exact ⟨.inl ⟨w,hw⟩,rfl⟩
      · obtain ⟨v,hv⟩ := hw
        exact ⟨.inr v,hv⟩
    choose z hz using this
    obtain ⟨Y',e,he⟩ := trial_of_grid t (z _) id
    have a := he H.incl k (p s) (s := s) (by rw [one_mul]; exact hp s) one_pos
    simp only [hz, one_mul, div_one, id_eq] at a
    have hw (Z) (w : Gens H k.range Z) :
        Sum.elim (f.comp H.incl).app (f.comp k).app (z Z w) = f w.1 := by
      rw [← hz Z w]
      cases z Z w <;> rfl
    have b := he (f.comp H.incl) (f.comp k) _ (hq (r*s)) hr
    simp only [hw, id_eq] at b
    rw [hv, via_val, inv_mul_eq_div]
    refine a.trans (Eq.trans ?_ b.symm)
    exact congrArg (max s 0 * H.sys.mass Y' - ·) (eq s e H.incl.app id H.incl_mem).symm
  rw [g.same (hp s) hu (dense s) t x a, hv, via_val, mul_inv_cancel_left₀ hr.ne']

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
