module

public import OAI.NumberTheory.Langlands.LatticeModifications.WVertex.Measure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Anchor
import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Includes

/-!
# Vanishing measurement with a spectator

Record the same mono/range with spectator (per
`../Pair/Illum/Includes`) together with concentration.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WVertex

open CategoryTheory.Langlands

open DG Pair Pair.Illum
open scoped Ac

set_option autoImplicit false

section
variable {S E : Ac.{0}} [Tensor S]
    {D : DGCat.{0}} [Stable D]
    {v : AF D.triCat.ac E} {s : Performance D S} {y : ActionA E S}

/-- Concentration persists under a spectator if at a compatible view. -/
theorem concentrated (m : s.action.ModData y v)
    (b : S) {X : D.triCat} (hi : Above v 0 X) (lo : Below v 0 X) :
    Above v 0 (s.action X b) ∧ Below v 0 (s.action X b) := by
  have z (j : ℤ) (h : IsZeroA (obs v X j)) :
      IsZeroA (obs v (s.action X b) j) :=
    let e := v.sampleIso ((s.actor b).exact.shift X j).some
    ((y.right b).map_isZero h).of_iso ((m.move _ b).trans e).symm
  exact ⟨fun j hj ↦ z j (hi j hj), fun j hj ↦ z j (lo j hj)⟩

end

section
variable {S E C : Ac.{0}} [Tensor S] [Abel S] [Abel E] [TensorExact S]
    {x : ActionA C S} {y : ActionA E S} {F : AF S E} {W : C}
    (t : Periscope F x y W)

private theorem also (h : F.Exact) (z : (ActionA.regular S).ModData y F)
    {X : C} {d : Mor X W} (m : (t.view.map d).Monic)
    {V : Sb t.wire} (r : t.read.inv.push (t.view.map d).range = F.sub V) (b : S) :
    (t.view.map (x.map d (aid b))).Monic ∧
      (t.go z b).inv.push (t.view.map (x.map d (aid b))).range =
        F.sub ((tRight b).sub V) := by
  obtain ⟨i, hi⟩ := read_inclusion t h V.incl_monic
    ⟨m, by rw [V.range_incl]; exact r⟩
  have u := read_spectator t z hi b
  have a := tRight_exact b
  constructor
  · rw [u.eq]
    exact (IsoA.inv_monic _).seq
      ((h.map_monic (a.map_monic V.incl_monic)).seq (IsoA.hom_monic _))
  · rw [← Mor.range_seq, u.inv_comm, (IsoA.inv_epic _).range_seq,
      ← h.sub_range]
    change F.sub ((tRight b).map V.incl).range = _
    rw [← a.sub_range, V.range_incl]

end

open Emission Supply PIT Exchange.Borealis

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}
    [Serre.Available.{0}]
    {F : Face} {a z : ℚ} {t : XP.Narrow (f.years I)} {k : Oriel.Assay t U F a m z}
    [Db.Law] {c : Seal.Mode} {wide : Qty → Prop} {e : Spool f U}
    {Y : Bare e F m c wide} {i : Y.Eye}

local notation "v" => Y.hall.view i
local notation "x₀" => Y.mount.showpiece.action

/-- Concentration and same reading through spectator. -/
theorem Measurement.spectator
    {Z : Y.O.C.ac} {d : Mor Z Y.O.seed}
    (h : Measurement k Y i d) (b : f.A U) :
    (Above (v) 0 (x₀ Z b) ∧ Below (v) 0 (x₀ Z b)) ∧
    (Above (v) 0 (Y.hall.w b) ∧ Below (v) 0 (Y.hall.w b)) ∧
    ((v).map ((x₀).map d (aid b))).Monic ∧
    ((Y.hall.atom i).run b).inv.push ((v).map ((x₀).map d (aid b))).range =
      (f.see U).sub ((tRight b).sub (token k (Y.focus.rootSlate i))) := by
  let p := Y.mount.peek Y.lens i.p i.live
  -- Here `p.go e.q b` is both the camera's `read` and the atom's `run`.
  exact ⟨concentrated p.act b h.source.above h.source.below,
    concentrated p.act b h.target.above h.target.below,
    also p (f.scales_see U).exact e.q h.mono h.reads b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WVertex
