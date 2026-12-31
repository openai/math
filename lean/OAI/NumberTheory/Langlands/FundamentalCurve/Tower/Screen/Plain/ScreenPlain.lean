module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.LitBy.ScreenLit
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.ScreenModel
import OAI.NumberTheory.Langlands.ResolutionLift

/-! # Plain full-level models: realization and lifting -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}

namespace Screen.Plain

variable {U : T.Screen y} {V : T.Screen x}
  [BasedLiftAPI false]

/-- Lift across any degree-preserving map of products, in the plain case. -/
theorem lift (h : U.Plain) (k : V.Plain) (f : (T.prod J).Emb (T.prod I))
    (hd : ∀ ⦃X⦄ (u : (T.prod J).pred X), T.d x (f u) = T.d y u) :
    ∃ m : BasedMap U.F V.F, U.Across V f m.toBasedTMap := by
  obtain ⟨m, hm⟩ := h.full.full.exists_lift_map h.generates k.full.model
    (by simp) f (fun _ u _ => by rw [k.full.d k.degree, h.full.d h.degree, hd])
  refine ⟨m, fun X u => ?_⟩
  obtain ⟨p, rfl⟩ := h.full.full u
  rw [hm, k.full.see_cut, h.full.see_cut]

variable [BasedTestAPI] [RegularResolutionAPI]
  [ActiveAPI] [B.Valid] [T.Valid]

/-- Full-level untwisted categories have strong realizations by any active. -/
theorem exists_litBy (h : U.Plain) (e : T.Active y) [e.Valid] :
    U.R.Coherent ∧ ∃ r, U.LitBy e r := by
  have hd : ∀ ⦃X⦄ (u : (T.prod J).pred X), e.model.d u = h.full.model.d u :=
    fun _ u => (e.d_cut u).trans (h.full.d h.degree u).symm
  obtain ⟨r, hr⟩ := h.full.full.exists_lift_map h.generates e.model
    (by simp) (.id _) (fun _ u _ => hd u)
  have hr' : ∀ ⦃X⦄ (u : (T.prod J).pred X), r.cut (h.full.model.cut u) = e.model.cut u := hr
  have cutExact := BasedTestAPI.cutExact r h.generates (by
    intro X u
    obtain ⟨p, rfl⟩ := h.full.full u
    rw [hr']
    exact hd p)
  let H : e.model.Resolution := ⟨h.full.model, r⟩
  have good := e.regular.good (show H.Valid false from
    ⟨h.full.full, h.generates, by simp, fun p => hr' p, cutExact⟩)
  refine ⟨good.coherent, r, ?_, good.strong, cutExact⟩
  intro X u
  obtain ⟨p, rfl⟩ := h.full.full u
  rw [h.full.see_cut]
  exact hr' p

end Screen.Plain
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
