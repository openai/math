module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ResolutionModel
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-! # Correspondence with full models -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}

namespace Screen

variable {X : B.R.N}

section

variable (y) {S : WireSys B.R.N} (M : S.ArithModel) (h : M.Full) (f : S.Emb (T.prod J))

/-- An arithmetic model interpreted in products. -/
@[instance_reducible]
def fromModel : T.Screen y :=
  ⟨M.R, M.F, f.comp (M.emb.inv h)⟩

theorem fromModel_see (u : S.pred X) :
    (fromModel y M h f).see (M.cut u) = f u := by
  change f (M.emb.inv h (M.emb u)) = _
  erw [WireSys.Emb.inv_app]

theorem fromModel_degree (hd : ∀ ⦃X⦄ (u : S.pred X), M.d u = T.d y (f u)) :
    (fromModel y M h f).Degree := by
  intro X p
  obtain ⟨u, rfl⟩ := h p
  rw [fromModel_see]
  exact hd u

theorem fromModel_full (hf : f.Surjective) :
    (fromModel y M h f).Full := by
  intro X p
  obtain ⟨u, rfl⟩ := hf p
  exact ⟨_, fromModel_see y M h f u⟩

end

namespace Full

variable {U : T.Screen y} (h : U.Full)

@[instance_reducible] def model : (T.prod J).ArithModel :=
  ⟨U.R, U.F, U.emb.inv h⟩

theorem see_cut (x : (T.prod J).pred X) : U.see (h.model.cut x) = x :=
  U.emb.app_inv h x

theorem cut_see (x : (U.bundle X).Cut) : h.model.cut (U.see x) = x :=
  U.emb.inv_app h x

theorem full : h.model.Full := U.emb.inv_surjective h

theorem d (hd : U.Degree) (x : (T.prod J).pred X) :
    h.model.d x = T.d y x :=
  (hd _).trans (congrArg _ (h.see_cut x))

end Full

end Screen
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
