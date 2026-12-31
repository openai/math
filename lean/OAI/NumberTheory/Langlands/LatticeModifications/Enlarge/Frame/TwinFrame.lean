module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Frame.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Twins
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Twinned
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Depot.Stock
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Drill
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Duplicate vertices in bore displays

Each year the possible entries go between the actual atoms that year. Each
address has an identity entry, supported throughout (old), hence covered by
every boost. Thus the displayed edges are of Depot type and the general
twinning property applies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT Supply Emission Filter
open scoped Ac
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

open DG _root_.CategoryTheory

namespace Frame

variable (F : Frame P) (b : Boosts P)

def Twins (x y : F.seed.Obj) := Enlarge.Twins P.U (F.grain x) (F.grain y)

/-- All allowed seed edges on these vertices. -/
def Abundant : Prop :=
  ∀ {x y} (f : Shoot P.M (F.grain x) (F.grain y)),
    (F.grain x).width ≤ (F.grain y).width →
    (∀ᶠ i in P.U.f, (P.M.bench i).s.Supports (P.H.region i) (f.val i).arr) →
      ∃ e : F.seed.edge x y, F.shoot e = f

theorem abundant_bonus (book live) : (bonus P book live).Abundant :=
  fun f w h => ⟨⟨f,w,h⟩,rfl⟩

section
variable (P) (i : I)

private abbrev mat {C : Ac.{0}} {G : AF (P.M.N i) C} {A : Active G} {x y}
    (f : Ent (P.M.R i) A x y) :
    Mat (P.M.R i) A (.single x) (.single y) :=
  fun _ _ => f

private abbrev year : Graph :=
  ⟨_, Ent (P.M.R i) (P.M.bench i).A⟩

private abbrev wire (q) (x : (year P i).Obj) :=
  P.M.wire i (((P.bill.stamp.batch i).mul (.single x)).mul q)

private def read (q : Pkt (P.M.N i) Grade) : (year P i).Rep (P.v.lamp i).C where
  obj x := (P.v.lamp i).eye.eval (wire P i q x)
  map f := (P.v.lamp i).eye.map
    (P.M.fire i (((mat P i f).wl (P.bill.stamp.batch i)).wr q))

private theorem support (x : (year P i).Obj) :
    (P.M.bench i).s.Supports (P.H.region i)
      (Ent.id (P.M.R i) (P.M.bench i).A x).arr := by
  have h := (Guard.coherent_ofRegion (i := i) P.H.region).id x.aux
  exact h.ofEq (x := x) (y := x) rfl

private theorem read_id (x : (year P i).Obj) (q) :
    (read P i q).map (Ent.id (P.M.R i) (P.M.bench i).A x) = 𝟙 _ := by
  have e : mat P i (Ent.id _ (P.M.bench i).A x) = .id _ _ _ := by
    apply Mat.ext
    rintro ⟨⟩ ⟨⟩
    rw [Mat.id_same]; rfl
  dsimp only [read]
  rw [e, Mat.wl_id, Mat.wr_id, Machine.fire_id, Bench.Eye.map_aid]
  rfl

private abbrev biggerYear : Graph :=
  ⟨_, Ent (P.M.R i) (b i).active⟩

private def biggerRead (q : Pkt (P.M.N i) Grade) :
    (biggerYear P b i).Rep (b i).H.C where
  obj x := (b i).eval (wire P i q x)
  map f := tube (b i) (((mat P i f).wl (P.bill.stamp.batch i)).wr q)

private theorem bigger_push {x y} (f : (year P i).edge x y) (q) :
    (biggerRead P b i q).map (drillCar (b i) f) =
      (b i).push.map ((read P i q).map f) := by
  change _ = (b i).map (P.M.fire i (((mat P i f).wl (P.bill.stamp.batch i)).wr q))
  rw [drill_tube, drill_wr, drill_wl]
  rfl

end

private def depot (a : F.Abundant) : Depot I P.F (Col → ℚ) where
  U := P.U
  H := F.gesso.H
  test := F.book.test
  year := year P
  cover i {_ _} f := (P.M.bench i).s.Supports (P.H.region i) f.arr
  spare i x y := ⟨0⟩
  read i p := read P i (p.val.box i)
  unit i x := ⟨_,support P i x,fun _ => read_id ..⟩
  seed := F.seed
  atYear i := ⟨fun x => (F.grain x).atom i, fun f => (F.shoot f).val i⟩
  label x := (F.grain x).width
  le := F.width
  authorized := F.supports
  stocked f l h := by
    obtain ⟨e,t⟩ := a f l h
    exact ⟨e,fun i => congrArg (fun s => Shoot.val s i) t⟩
  live := F.live
  amap := F.amap

private def boreDepot : Depot I P.F (Col → ℚ) where
  U := P.U
  H i := (b i).H
  test := F.book.test
  year := biggerYear P b
  cover i {_ _} f := (b i).covers (P.H.region i) (P.bill.edict.region i) f.arr
  spare i x y := ⟨0⟩
  read i p := biggerRead P b i (p.val.box i)
  unit i x := by
    refine ⟨drillCar (b i) (Ent.id _ _ x), (b i).old (support P i x), ?_⟩
    intro p
    rw [bigger_push, read_id]
    exact (b i).push.map_aid _
  seed := (F.bore b).seed
  atYear i := ⟨fun x => (F.grain x).atom i, fun f => f.shoot i⟩
  label x := (F.grain x).width
  le f := f.width
  authorized f := f.supports
  stocked f l h := ⟨⟨f,l,h⟩,fun _ => rfl⟩
  live := F.live
  amap := (F.easel b).larger.map

theorem twinned (a : F.Abundant) : Twinned F.studio.roll F.Twins :=
  (F.depot a).twinned (fun _ _ h => h.1) (fun _ _ h => Enlarge.Twins.atom h)

theorem bore_twinned : Twinned (F.bore b).roll F.Twins :=
  (F.boreDepot b).twinned (fun _ _ h => h.1) (fun _ _ h => Enlarge.Twins.atom h)

end Frame

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
