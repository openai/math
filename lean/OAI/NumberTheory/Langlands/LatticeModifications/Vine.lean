module

public import OAI.NumberTheory.Langlands.LatticeModifications.Trellis
public import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsMotion
public import OAI.NumberTheory.Langlands.AG.Gr.Ac.GD

import OAI.NumberTheory.Langlands.LatticeModifications.Passport
import OAI.NumberTheory.Langlands.AG.EQC.Exterior

/-! # Panel linearization on the atlas -/

open CategoryTheory
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} {k : Type} [Field k]
    [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E]
    {w : List (Step n E)} {σ : Equiv.Perm E} {l u : ℕ∞}

namespace uAtlas

variable (p k σ) (h : Room w l u) (hu : 0 < u)

private def gild :
    GD.Map (actStd p k σ w h hu).gd (action p k σ h).gd (embedStd ..) where
  arr :=
    { app x := ⟨((jetPerf.arrow _ _ _ _ hu).app x.1,x.2.val.1), arrow_link hu x.1 x.2⟩
      naturality _ _ := Subtype.ext (Prod.ext (Hom.naturality ..) rfl) }
  src _ := rfl
  tgt _ := (val_actStd ..).symm
  comp _ _ _ := Subtype.ext (Prod.ext (jetPerf.arrow_mul ..) rfl)


open chain chain.panel GhostSystem.Lat

public lemma vine (hl : 1 ≤ l) :
    Vine (actStd p k σ w h hu).gd (embedStd .. ≫ returnLeg.path ..) := by
  intro s a i j e d
  let f : uAtlas p k σ w l ⟶ chain p k [s] := returnLeg.path .. ≫ a
  have top : VertexSeat f s.factor (high ..) := by
    refine ⟨i,0,fun x => ?_⟩
    rw [shrinkBy_zero]
    change lat.lattice ((a ≫ src ..).app x.path _) = _
    rw [e]; rfl
  have bot : VertexSeat f s.factor (low ..) := by
    refine ⟨j, s.grShift,fun x => ?_⟩
    change shrinkBy _ (lat.lattice ((a ≫ tgt ..).app x.path _)) = _
    rw [d]; rfl
  let r := vertexPassport h hu top bot (d := 1) (by simpa using hl) (down ..).shrink_le
  let L := (r.descend (down ..).le).det ((panel.quotient_rank ..).pull f)
  exact ⟨L.pull (gild ..),rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
