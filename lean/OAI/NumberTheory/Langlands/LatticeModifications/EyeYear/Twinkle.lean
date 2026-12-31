module

public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Flicker
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Blink
public import OAI.NumberTheory.Langlands.LatticeModifications.Snap
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-! # Twinkle: fixed-width independence for Wh record -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory DG Lab Probe Emission XP Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

  (c : Seal.Mode)
  (w v v' : (x.scene U F m).seed.Obj)

/-- Single alignment of bare seeds preserving records at all orders y,
simultaneously. -/
def Twinkle (t : Narrow x) (a : ℚ) : Prop :=
  ∃ i : ((x.scene U F m).gen c).obj w ≅ ((x.scene U F m).gen c).obj v,
    ∀ {y z z' X X'} {f : X ⟶ ((x.scene U F m).gen c).obj w}
      {g : X' ⟶ ((x.scene U F m).gen c).obj v},
      Wh t U F a m c z w y f → Wh t U F a m c z' v y g →
      Same (f ≫ i.hom) g

namespace Twinkle

variable {c w v v'} (e : Table t U F a m)

lemma symm (h : Twinkle c w v t a) : Twinkle c v w t a := by
  obtain ⟨i,k⟩ := h
  refine ⟨i.symm,fun p q => ?_⟩
  simpa using (k q p).symm.post i.inv

include e

lemma refl : Twinkle c w w t a :=
  ⟨Iso.refl _,fun p q => by simpa using e.unique p q⟩


lemma trans (hc : c.up) (h : Twinkle c w v t a) (h' : Twinkle c v v' t a) :
    Twinkle c w v' t a := by
  obtain ⟨i,k⟩ := h
  obtain ⟨i',k'⟩ := h'
  refine ⟨i ≪≫ i',fun p q => ?_⟩
  obtain ⟨_,_,r⟩ := e.create hc c v _ p.choose
  rw [Iso.trans_hom,← Category.assoc]
  exact ((k p r).post i'.hom).trans (k' r q)

lemma step (hc : c.up) (u : (x.scene U F m).seed.edge w v)
    (ew : wide w = wide v) (er : rate w = rate v) (i : IsIso (pushed u c)) :
    Twinkle c w v t a :=
  ⟨asIso (pushed u c),fun p q => e.unique (e.flicker u hc ew er i p) q⟩

end Twinkle

variable {c w v} {b : x.Buttons} {s : ℕ → ℕ} {d : Deck U}

-- Adapts Snapping.orbit.
lemma Table.twinkle [SnapLaw] (e : Table t U F a m)
    (h : x.Age U b s d F m) (hc : c.up)
    (ew : wide w = wide v) (er : rate w = rate v) :
    Twinkle c w v t a := by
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
      Twinkle c (U := U) (F := F) (m := m) (⟨g,hg⟩,y) (⟨g',hg'⟩,y) t a from
    this walk _ _
  intro _ _ go
  induction go with
  | refl => exact fun _ _ => Twinkle.refl e

  | step ha hb f rise =>
    have legal : H.Legal f := rise.legal rfl (.of_forall fun _ => le_rfl)
    intro _ _
    let a₀ : H.grove.V := ⟨_,ha.1⟩
    let a₁ : H.grove.V := ⟨_,hb.1⟩
    let u : H.grove.edge a₀ a₁ := ⟨f,legal⟩
    let v : (x.scene U F m).seed.edge (a₀,y) (a₁,y) := .horizontal u y
    exact Twinkle.step e hc v
      (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm)
      (sn (v := a₀) (w := a₁) u (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm) rise y)
  | symm _ ih => exact fun _ _ => (ih _ _).symm
  | trans p _ i j =>
    exact fun _ _ => Twinkle.trans e hc (i _ p.ends.2.1) (j _ _)


lemma rate_one (h : Ordinary w) : rate w = 1 :=
  Tendsto.limUnder_eq (Tendsto.congr (fun i => (Grain.weight_box _ i).symm) h)

omit [Serre.Available] in
theorem blinkProof [SnapLaw] : Blink where
  same hb c := by
    intro w v hw hv ew
    have er : rate w = rate v := (rate_one hw).trans (rate_one hv).symm
    have h := hb.choose_spec.age
    obtain ⟨w,y⟩ := w
    obtain ⟨v,y'⟩ := v
    obtain rfl : y = y' := Subsingleton.elim _ _
    exact Emission.Years.Snapping.orbit h (SnapLaw.snapping h c) w v ew er y

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear
