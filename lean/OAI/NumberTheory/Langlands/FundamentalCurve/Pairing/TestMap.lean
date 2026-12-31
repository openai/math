module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Pull

/-! # Transport of order tests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites HeckeLFunctions

variable {k : Type} [CommRing k] {D D' D'' : Display k} {P P' P'' : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
  [AddCommGroup P''] [Module ℝ P'']

/-- Test-level data for a support change. -/
structure TestMap (L : Orders D P) (X : D.Test) (L' : Orders D' P') (X' : D'.Test)
    (g : X.base.unop ⟶ X'.base.unop) (φ : P →ₗ[ℝ] P') (s : L.S) (s' : L'.S) : Prop where
  patch : (L'.patch s').on X' ≤ preim g.hom.toRingHom ((L.patch s).on X)
  fit {p} : L.Fits s p → L'.Fits s' (φ p)
  test {N p e u} : L.Test s X N p e u →
    L'.Test s' X' N (φ p) (φ e) (unitsMap (Reg.pullO g patch) u)

namespace TestMap

variable {L : Orders D P} {X : D.Test} {L' : Orders D' P'} {X' : D'.Test}
  {L'' : Orders D'' P''} {X'' : D''.Test}
  {s : L.S} {s' : L'.S} {s'' : L''.S}
  {g : X.base.unop ⟶ X'.base.unop} {φ : P →ₗ[ℝ] P'}
  {g' : X'.base.unop ⟶ X''.base.unop} {φ' : P' →ₗ[ℝ] P''}

lemma comp (a : TestMap L X L' X' g φ s s') (b : TestMap L' X' L'' X'' g' φ' s' s'') :
    TestMap L X L'' X'' (g ≫ g') (φ'.comp φ) s s'' where
  patch := b.patch.trans (preim_mono _ a.patch)
  fit h := b.fit (a.fit h)
  test h := by
    rw [← Reg.pullO_pullO g g' a.patch b.patch]
    exact b.test (a.test h)

/-- Restriction along a test morphism. -/
lemma pull {Y : D.Test} (L : Orders D P) (f : Y ⟶ X) (s) :
    TestMap L X L Y (baseMap f).unop LinearMap.id s s where
  patch := ((L.patch s).map f).ge
  fit h := h
  test h := h.pull f

variable [Lattice P] [L.Law]

lemma res {t} (h : s ≤ t) :
    TestMap L X L X (𝟙 _) LinearMap.id s t where
  patch := L.patch_anti h X
  fit hp := hp.mono h
  test hp := by
    erw [Reg.pullO_id]
    exact hp.res h

variable {F : DisplayMap D' D}

lemma transport_obj (t : L.Transports L' F φ s s') (X' : D'.Test) :
    TestMap L (F.obj X') L' X' (𝟙 _) φ s s' where
  patch := t.patch X'
  fit := t.fit
  test hp := by
    erw [Reg.pullO_id]
    exact t.test hp

lemma transport (t : L.Transports L' F φ s s') (f : F.obj X' ⟶ X) :
    TestMap L X L' X' (baseMap f).unop φ s s' := by
  simpa only [Category.comp_id, LinearMap.comp_id] using
    (pull L f s).comp (transport_obj t X')

end TestMap

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
