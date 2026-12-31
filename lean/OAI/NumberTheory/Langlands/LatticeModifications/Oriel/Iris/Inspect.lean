module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Iris

/-! # Moving an iris across an isomorphism -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac

open CategoryTheory.Functor

-- Composite frame projections.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {c z : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

variable (k : Stereoscope t U F a m d) (v : Monocle t U F a m)
  (S : (bare x U F m).studio.Sightline F.cone c Y)
  (S' : (t.bill U F a m).studio.Sightline (wedge F a).cone z (v.mint Y))
  {F₀ : (x.venue U c F m).C ⟶ (tab t U F a m z).C}
  (V : Voucher F₀)


namespace Iris

variable {k v S S' V}
    {i : Line ℚ d}
    {g g' : (tab t U F a m z).C.Obj ⥤ (silver Y.metal).C.Obj}

theorem shift (d : Iris k v S S' V i g) (e : g' ≅ g) :
    Nonempty (Iris k v S S' V i g') := by
  refine ⟨isoWhiskerLeft _ e ≪≫ d.toBare, isoWhiskerLeft _ e ≪≫ d.toPaid, fun w l => ?_⟩
  obtain ⟨l',h,r⟩ := d.square w l
  refine ⟨l',h,?_⟩
  change (e.hom.app _ ≫ _) ≫ _ = _ ≫ (e.hom.app _ ≫ _) ≫ _
  erw [Category.assoc,r, Category.assoc (e.hom.app _) _ ((silverIn Y.metal).h.map _),
      ← e.hom.naturality_assoc]
  rfl

end Iris
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
