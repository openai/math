module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.AbbeyLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Gale

/-!
# Abbey at the festival

Exhibit both speeds *before* going all the way to Quotes.
This also doesn't involve choosing actual prices or bands.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture XP DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair.Illum

set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}] [Db.Law]

/-- Same qualifications as in `Abbey`; it asks Mount for nonvacuity. -/
structure Nativity (W : Palace S) : Prop where
  returns {P : Pulp W} {I : Type} {U : UFrame I} {G : Face}
      {i : (P.seat.script.theme I).Pad U} {c : Seal.Mode}
      {χ : (P.chapel G i c).C.Obj → ℂ} :
    P.Viable → P.seat.sys.Attained → U.CI → G.Nonempty →
    (P.patch I).Fits ⊤ G P.face i →
    P.Laud G i c χ ∨ P.Chorus G i c χ →
    let f := W.hall.globe P.seat.dress
    ∀ (x : StarFinder f U G i.data c) {e : Spool f U}, Mount e x.focus →
      let j := TFun.id f.H
      Cryos.Bora f c P.ask G P.face i j χ (fun _ ↦ χ) ∧ j.HC
  bench {P : Pulp W} {I : Type} {U : UFrame I} {G : Face}
      {i : (P.seat.script.theme I).Pad U} {c : Seal.Mode} :
    P.Viable → P.seat.sys.Attained → U.CI → G.Nonempty →
    (P.patch I).Fits ⊤ G P.face i →
    ∃ d, (P.chapel G i c).P.Bench d

lemma Nativity.solvent {W : Palace S} (h : Nativity W)
    {P : Pulp W} {I : Type} {U : UFrame I} {G : Face}
    {i : (P.seat.script.theme I).Pad U} {c : Seal.Mode} {z : G → ℂ} :
    P.Viable → P.seat.sys.Attained → U.CI → G.Nonempty →
    (P.patch I).Fits ⊤ G P.face i →
    z ∈ G.cone.tube → ∀ X, 0 ≤ ((P.chapel G i c).P.fare z X).m := by
  intro v att ci ne fit hz X
  obtain ⟨_, b⟩ := h.bench (c := c) v att ci ne fit
  exact (b.fare_basic (G.cone.tube_subset_ctube hz) X).nonneg

lemma Nativity.chorus {W : Palace S} (h : Nativity W)
    {P : Pulp W} {I : Type} {U : UFrame I} {G : Face}
    {i : (P.seat.script.theme I).Pad U} {c : Seal.Mode}
    {χ : (P.chapel G i c).C.Obj → ℂ} :
    P.Viable → P.seat.sys.Attained → U.CI → G.Nonempty →
    (P.patch I).Fits ⊤ G P.face i →
    χ ∈ Submodule.span ℂ {y | P.Laud G i c y} →
    P.Chorus G i c χ := by
  intro v att ci ne fit mem
  have hz := G.cone.base_mem
  refine ⟨_, hz, fun ε he => ⟨χ, mem, fun X ↦ ?_⟩⟩
  rw [sub_self, Pi.zero_apply, norm_zero]
  exact mul_nonneg he.le (h.solvent v att ci ne fit hz X)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
