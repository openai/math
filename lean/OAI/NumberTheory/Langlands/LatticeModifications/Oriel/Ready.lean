module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Hood
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-! # Rig readiness -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP Flight
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

-- DG-deferred lights.
set_option backward.isDefEq.lazyProjDelta false


variable [DayLaw] [CastLaw] [Service] [CanvasLaw] [IrisAPI] [HoodAPI] [MonocleAPI]

lemma readyRig (hb : t.Backed U F a m b s) (up : c.up) (z) :
    ∃ (σ : Type) (_ : Fintype σ) (d : σ → ℕ),
      Nonempty (Rig t U F a m b s c z d) := by
  obtain ⟨_,_,_,k,-,high⟩ := (HoodAPI.hood hb).wheel
  obtain ⟨v⟩ := MonocleAPI.get hb
  have g := (bare x U F m).studio.heart.master.toGood
  obtain ⟨S⟩ := hb.life.polished.toProduction.valid.sightline z (v.good g)
  obtain ⟨S₀⟩ := hb.choose_spec.age.polished.toProduction.valid.sightline c g
  obtain ⟨F₀,h⟩ := (hb.valid c z).sold
  obtain ⟨V⟩ := h.gen
  obtain ⟨_,p⟩ := Scene.tube_nonempty F.cone
  obtain ⟨u,q,rfl⟩ := k.covers p
  obtain ⟨j,t,d⟩ := IrisAPI.focus k v S₀ S V hb g h k.cal'.pencil k.route
    ⟨u,Stencil.soft q p⟩
  exact ⟨_,_,_,⟨⟨up,hb,k,high,v,_,g,S,F₀,V,h,j,t,
    fun _ => (d _ _ rfl).some.toPaid⟩⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
