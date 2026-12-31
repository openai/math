module

public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Twinkle
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-!
# One path across seeds, preserving vanishing records simultaneously
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.CategoryTheory DG Supply PIT Emission XP Oriel
open scoped Ac

-- Keep large parameters folded.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {c : Seal.Mode}
  {w v v' : (x.scene U F m).seed.Obj}

namespace EyeYear

local notation "seed" => Graph.Rep.obj (Scene.gen (Years.scene x U F m) c)

inductive SeedPath : {w v : (x.scene U F m).seed.Obj} → (seed w ≅ seed v) → Prop
| refl {w : (x.scene U F m).seed.Obj} : SeedPath (Iso.refl (seed w))
| symm {w v : (x.scene U F m).seed.Obj} {i : seed w ≅ seed v} : SeedPath i → SeedPath i.symm
| trans {w v v' : (x.scene U F m).seed.Obj} {i : seed w ≅ seed v} {j : seed v ≅ seed v'} :
    SeedPath i → SeedPath j → SeedPath (i ≪≫ j)
| step {w v : (x.scene U F m).seed.Obj} (u : (x.scene U F m).seed.edge w v)
    (ew : wide w = wide v) (er : rate w = rate v) (h : IsIso (pushed u c)) :
    SeedPath (asIso (pushed u c))

lemma SeedPath.invariants {i : seed w ≅ seed v} (path : SeedPath i) :
    wide w = wide v ∧ rate w = rate v := by
  induction path with
  | refl => exact ⟨rfl,rfl⟩
  | symm _ e => exact ⟨e.1.symm,e.2.symm⟩
  | trans _ _ e e' => exact ⟨e.1.trans e'.1,e.2.trans e'.2⟩
  | step _ ew er => exact ⟨ew,er⟩

-- Repeat a short argument from `Table.twinkle` (itself adapting
-- `Snapping.orbit`) to also extract the path.
lemma seedPath [SnapLaw] (c : Seal.Mode)
    {b s d} (h : x.Age U b s d F m)
    (ew : wide w = wide v) (er : rate w = rate v) :
    ∃ i : ((x.scene U F m).gen c).obj w ≅ ((x.scene U F m).gen c).obj v, SeedPath i := by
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
      ∃ i : ((x.scene U F m).gen c).obj (⟨g,hg⟩,y) ≅
          ((x.scene U F m).gen c).obj (⟨g',hg'⟩,y), SeedPath i from
    this walk _ _
  intro _ _ go
  induction go with
  | refl => exact fun _ _ => ⟨_,.refl⟩

  | step ha hb f rise =>
    have legal : H.Legal f := rise.legal rfl (.of_forall fun _ => le_rfl)
    intro _ _
    let a₀ : H.grove.V := ⟨_,ha.1⟩
    let a₁ : H.grove.V := ⟨_,hb.1⟩
    let u : H.grove.edge a₀ a₁ := ⟨f,legal⟩
    let v : (x.scene U F m).seed.edge (a₀,y) (a₁,y) := .horizontal u y
    exact ⟨_,.step v
      (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm)
      (sn (v := a₀) (w := a₁) u (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm) rise y)⟩
  | symm _ ih =>
    intro u v
    obtain ⟨_,p⟩ := ih v u
    exact ⟨_,p.symm⟩
  | trans p _ i j =>
    intro u v
    obtain ⟨_,q⟩ := i u p.ends.2.1
    obtain ⟨_,r⟩ := j p.ends.2.1 v
    exact ⟨_,q.trans r⟩

variable {A B : (x.venue U c F m).C.Obj} {z : Seal.Mode} {y : ℚ}

private lemma wh_of_same {f : A ⟶ seed w} {g : B ⟶ seed w}
    (h : Wh t U F a m c z w y f) (s : Same g f) :
    Wh t U F a m c z w y g := by
  obtain ⟨i,rfl⟩ := s
  obtain ⟨pos,R,t,j,k,eq⟩ := h
  refine ⟨pos,R,t,j,R.h.mapIso i ≪≫ k,?_⟩
  rw [Functor.map_comp,Category.assoc,eq,← Category.assoc]
  rfl

lemma SeedPath.wh_iff {i : seed w ≅ seed v}
    (path : SeedPath i) (hc : c.up) (e : Table t U F a m)
    (f : A ⟶ seed w) :
    Wh t U F a m c z v y (f ≫ i.hom) ↔ Wh t U F a m c z w y f := by
  induction path with
  | refl => simp
  | symm _ ih =>
    rw [← ih]
    simp
  | trans _ _ i j => rw [Iso.trans_hom, ← Category.assoc,j,i]
  | @step w v u ew er h =>
    refine ⟨fun r => ?_,e.flicker u hc ew er h⟩
    obtain ⟨_,_,p⟩ := e.create hc z w y r.choose
    apply wh_of_same p
    have q := e.unique r (e.flicker u hc ew er h p)
    change Same (f ≫ pushed u c) (_ ≫ pushed u c) at q
    simpa only [Category.assoc,IsIso.hom_inv_id,Category.comp_id] using q.post (inv (pushed u c))

end EyeYear
end OAI.NumberTheory.Langlands.LatticeModifications
