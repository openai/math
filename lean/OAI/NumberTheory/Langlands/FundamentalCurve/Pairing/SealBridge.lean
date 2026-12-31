module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Seal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Bridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Tallies.TallyMap
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Global
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-! # Tropical transport and descent -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n n' : ℕ} {K K' : Kit k} {m : Metering K} {m' : Metering K'}
variable {D D' : Display k}
variable {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
variable {U : Setup D P} {X : D.Test} {F : Panel K (K.ord n) X.base.unop}
variable {U' : Setup D' P'} {X' : D'.Test} {F' : Panel K' (K'.ord n') X'.base.unop}
variable {A : DisplayMap D' D} {u : Route K K' n n'}

variable [NeZero n] [Points.HeightAPI k]

section

variable [NeZero n'] [IsOrderedAddMonoid P'] [IsOrderedModule ℝ P']
variable (g : Page U X F m) (g' : Page U' X' F' m')
variable (b : Bridge X F m X' F' m' A u)
variable {φ : P →ₗ[ℝ] P'} (hf : U.Compare U' A φ)

include g g' b hf

theorem Bridge.seal {t p x} (hx : Seal U X F m t p x) :
    Seal U' X' F' m' (u.pullT t) (φ p) ((decMor _ hf.mapping).sections x) := by
  obtain ⟨f,c⟩ := b
  let := g.good
  let := g'.good
  unfold Seal
  rw [VMor.sections_app, ← x.natural f]
  exact Tallies.transport hx g.valid g'.valid hf f c

theorem Bridge.stamp_eq {t p} (h : Sealed U X F m t p) :
    stamp U' X' F' m' (u.pullT t) (φ p) =
      (decMor _ hf.mapping).sections (stamp U X F m t p) :=
  (b.seal g g' hf h.stamped).eq g'

end

theorem Folio.sealed [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
    {V : Setup D' P} {Y : D'.Test} {G : Panel K (K.ord n) Y.base.unop}
    (h : Folio U V A Y G m)
    {t p} (ha : Aligned U.ord (A.obj Y) G m t p) :
    Sealed V Y G m t p := by
  obtain ⟨x,hx⟩ := h.large.rated.well.exists' ha
  have w := h.large.valid
  let := h.large.good
  let := h.small.good
  obtain ⟨z,hz⟩ := h.descend (Q := dPaper U)
    (fun X _ => ⟨fun _ _ => Locally.eqm (X := (U.dec X).test) (Deco.isSheaf_d k) .of_empty⟩)
    x (by
      intro _ _ _ r f g cf cg
      exact r.well.unique (hx.pull w f cf) (hx.pull w g cg))
  refine ⟨Γₘ.map (decMor _ h.cmp.mapping).hom z, ?_⟩
  unfold Seal
  rw [Γₘ.map_app,hz]
  have hr := hx.transport w w h.cmp (𝟙 _) (X' := Y) (F' := G)
    (u := K.route (𝟙 _)) (by rw [baseMap_id]; exact G.carries_id m)
  have eq : ((U.family.hom (𝟙 (A.obj Y))).dmap x) = x :=
    ConcreteCategory.congr_hom ((dPaper U).map_id _) x
  rw [K.id_pullT,eq] at hr
  exact hr

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
