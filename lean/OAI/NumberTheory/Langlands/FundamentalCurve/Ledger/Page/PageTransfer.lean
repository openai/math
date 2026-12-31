module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageBasic

/-!
# Comparing under embeddings by generation

Given two ways to embed one arena into another: agreement on
sections and on kernels (from a held page to a held page), with
a common radix, implies agreement on jets. The target-ledger
fields are split out as implicit parameters to express that the
tape wires agree.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page

open Filter WireSys
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {S T : WireSys C} {E : Ledger S}
    {a : E.Page} {d : ℝ} {p : Nat.Primes}

theorem transfer {r q m s H l} {b : (@Ledger.mk _ _ T E.T r q m s H l).Page}
    (h : a.Holds d) (k : b.Holds d) (t : a.Travels d id p) (t' : b.Travels d id p)
    (hr : E.rad p = r p) (hm : E.mult = m)
    (f g : S.Emb T)
    (hK : ∀ w, f (a.K w) = b.K w) {X}
    (hs : ∀ w (x : S.pred X), f (E.sections w x) = s w (g x))
    {w : NNReal} (hw : d ≤ w) (x : S.pred X) :
    f (a.jet w x) = b.jet w (g x) := by
  have hd (u) : f (a.den u X) = b.den u X := by rw [den,f.app_lcyl,hK]; rfl
  obtain ⟨z,tz,hz⟩ := h.dense x
  refine tendsto_nhds_unique_of_eventuallyEq
    (((isometry_iff_dist_eq.mpr f.dist_app).continuous.comp (h.continuous hw)).continuousAt.tendsto.comp tz)
    (((k.continuous hw).comp (isometry_iff_dist_eq.mpr g.dist_app).continuous).continuousAt.tendsto.comp tz)
    (Eventually.of_forall fun n => ?_)
  obtain ⟨c,hc⟩ := hz n
  obtain ⟨u,hu,hud⟩ : ∃ u : NNReal, w ≤ u ∧ d ≤ u+c :=
    ⟨⟨_,w.coe_nonneg.trans (le_max_left _ (d-c))⟩,
     NNReal.coe_le_coe.mp (le_max_left ..), sub_le_iff_le_add.mp (le_max_right ..)⟩
  have fit := hw.trans hu
  have eq : f (a.jet u (z n)) = b.jet u (g (z n)) := by
    apply eq_of_le_of_rk_ge
    · rw [h.generated_eq fit hc hud, f.app_sup, hd, hs]
      exact sup_le (k.sections_le fit _) (k.den_le fit _)
    · rw [k.rank fit, g.rk_app, f.rk_app, h.rank fit, ← hd, f.rk_app, hm]
  have e : a.jet w (z n) = S.pre (X ◁ₐ E.rad p w u) (a.jet u (z n)) :=
    (t hw hu _).symm
  dsimp only [Function.comp_apply]
  rw [e,f.app_pre,eq,hr]
  exact t' hw hu _

end OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page
