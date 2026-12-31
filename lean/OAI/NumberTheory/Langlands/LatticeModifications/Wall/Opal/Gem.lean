module

public import OAI.NumberTheory.Langlands.AG.Eval
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed

/-!
# Precision zoom and its map of models
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R}

def amplify (e : ℕ+) (N : Precision S) : Precision S :=
  fun i => (N i).map (e * ·)

open Polynomial in
/-- B more precise than A. The parameter on A receives the
`e`-th power of the parameter on B. -/
structure Zoom (A B : Ordnance S) (e : ℕ+) : Prop where
  depth : A.depth = e.val * B.depth
  floor : B.floor ≤ A.floor
  fit i : Precision.power X (amplify e A.N i) ∣ B.T.q i - (A.T.pow e).q i
  precision i : Precision.power (X : R.k[X]) (amplify e A.N i) ∣ Precision.power X (B.N i)

variable {A B : Ordnance S} {O : Layer S}

/-- Map of models over the change of parameter, equipped
with fee pullback, with special-fibre equivariance as usual. -/
structure Gem (e : ℕ+) (X : A.Cell O) (Y : B.Cell O) where
  m : Y.M.Map X.M
  ram : m.layer.e = e
  identity : m.layer.sp = 𝟙 _
  fee : VDivR X.farm.param →ₗ[ℝ] VDivR Y.farm.param
  scalar : fee (VDivR.scalar _) = e.val • VDivR.scalar _
  ok : (⟨fee, _, m.special.gdMap⟩ : X.farm.Transplant Y.farm).OK
  eval (V : ValEnv R.k) (y : Y.M.space V.R) (hy hx d) :
    VDivR.eval V y hy (fee d) = VDivR.eval V (m.map.app y) hx d

class Faceted (S : Shape R) : Prop where
  rise {A B : Ordnance S} {e : ℕ+} {r : Reed S} :
    Zoom A B e → ∀ X : A.Cell r.layer, ∃ Y : B.Cell r.layer, Nonempty (Gem e X Y)

namespace Gem

variable {e : ℕ+} {X : A.Cell O} {Y : B.Cell O} (g : Gem e X Y)

abbrev transplant : X.farm.Transplant Y.farm := ⟨g.fee, _, g.m.special.gdMap⟩

lemma over : g.m.special.map ≫ X.M.special.map = Y.M.special.map := by
  rw [g.m.special.over, g.identity, Category.comp_id]

lemma base {C} (y : Y.M.space C) :
    O.base.app (X.M.map.app (g.m.map.app y)) = O.base.app (Y.M.map.app y) := by
  rw [← Space.comp_app g.m.map, g.m.over, Space.comp_app, g.m.layer.base, S.forget_refl]

lemma param {C} (y : Y.M.space C) :
    X.farm.param.val (g.m.map.app y) = Y.farm.param.val y ^ e.val := by
  change core.proj R.p _ (O.t.app ((g.m.map ≫ X.M.map).app y)) = _
  rw [g.m.over,Space.comp_app,g.m.layer.t,g.ram]
  exact map_pow (core.proj R.p _).hom _ _

lemma away : Y.farm.param.Away X.farm.param g.m.map := by
  intro V y h
  erw [g.param]
  exact h.pow _

end Gem

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
