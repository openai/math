module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation.Transfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Snap
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-! # Comparing seeds -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation

open _root_.CategoryTheory DG Lab Probe Filter Supply PIT Emission XP Oriel EyeYear Stern
open scoped Ac

set_option autoImplicit false

-- Control projection defeq cost on nested categories
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
  {w v : (x.scene U F m).seed.Obj}

variable (c w v) in
/-- Isomorphism comparing all positive arrows of all stable paints at once. -/
def Alignment : Prop :=
  ∃ i : Stern.seed U F m c w ≅ Stern.seed U F m c v,
    ∀ {P} (_ : Stable U F m c P) {X} (f : X ⟶ _),
      Pos U F m c w P f ↔ Pos U F m c v P (f ≫ i.hom)

namespace Alignment

lemma refl : Alignment c w w :=
  ⟨Iso.refl _, fun _ _ _ => by simp⟩

lemma symm (h : Alignment c w v) : Alignment c v w :=
  let ⟨i,k⟩ := h
  ⟨i.symm, fun p _ f => by simpa using (k p (f ≫ i.inv)).symm⟩

lemma trans {w' : (x.scene U F m).seed.Obj} (h : Alignment c w v) (h' : Alignment c v w') :
    Alignment c w w' := by
  obtain ⟨i,k⟩ := h
  obtain ⟨j,l⟩ := h'
  refine ⟨i ≪≫ j, fun p _ f => ?_⟩
  rw [k p, Iso.trans_hom, ← Category.assoc, l p]

lemma step (r : Register x U F m) (u : (x.scene U F m).seed.edge w v)
    (ew : wide w = wide v) (er : rate w = rate v) (i : IsIso (pushed u c)) :
    Alignment c w v :=
  ⟨asIso (pushed u c), fun h _ f => transfer r u f ew er i h⟩

-- Adapts EyeYear.Table.twinkle.
lemma exists_of_equal [Atlas] [SnapLaw] {b s d} (h : x.Age U b s d F m)
    (ew : wide w = wide v) (er : rate w = rate v) :
    Alignment c w v := by
  have sn : x.Snapping U F m c := SnapLaw.snapping h c
  obtain ⟨w,y⟩ := w
  obtain ⟨v,y'⟩ := v
  obtain rfl : y = y' := Subsingleton.elim _ _
  let H := (x.stage U).hedge m F
  let N g := H.Grown g ∧ g.width = w.val.width ∧
    rank (x.machine m) U g.box = rate (x := x) (U := U) (F := F) (m := m) (w,y)
  have walk : Libration U H.region id N w.val v.val :=
    Hedge.librate (H := H) h.aboard.stock h.scenery.rolesSeed.has
      h.aboard.toFoundation.wealth h.scenery.regionSeed
      ⟨w.property,rfl,rfl⟩ ⟨v.property,ew.symm,er.symm⟩
  suffices ∀ {g g'}, Libration U H.region id N g g' → ∀ hg hg',
      Alignment c (U := U) (F := F) (m := m) (⟨g,hg⟩,y) (⟨g',hg'⟩,y) from
    this walk _ _
  intro _ _ go
  induction go with
  | refl => exact fun _ _ => Alignment.refl
  | step ha hb f rise =>
    have legal : H.Legal f := rise.legal rfl (.of_forall fun _ => le_rfl)
    intro _ _
    let a₀ : H.grove.V := ⟨_,ha.1⟩
    let a₁ : H.grove.V := ⟨_,hb.1⟩
    let u : H.grove.edge a₀ a₁ := ⟨f,legal⟩
    let v : (x.scene U F m).seed.edge (a₀,y) (a₁,y) := .horizontal u y
    exact Alignment.step (Atlas.bare h) v
      (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm)
      (sn (v := a₀) (w := a₁) u (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm) rise y)
  | symm _ ih => exact fun _ _ => (ih _ _).symm
  | trans p _ i j =>
    exact fun _ _ => Alignment.trans (i _ p.ends.2.1) (j _ _)

end Alignment

end OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation
