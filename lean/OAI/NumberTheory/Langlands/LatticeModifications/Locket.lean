module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedWheel
public import OAI.NumberTheory.Langlands.SageDab
public import OAI.NumberTheory.Langlands.AG.Semantics

/-!
# A plate bridging two trays in a single slot
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set _root_.CategoryTheory AG Space Wall.Mint

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}

structure Locket (p : ℕ) (k : Type) (σ : E ≃ E) (n : ℕ) where
  pre : List (Step n E)
  x : Step n E
  y : Step n E
  post : List (Step n E)
  rx : x.rank = 1
  ry : y.rank = 1
  a : ℕ
  t : ℕ
  l : ℕ
  s : ℕ
  m₁ : MarkRange (pre ++ ([x,y] ++ post)) a t l
  m₂ : MarkRange (pre ++ ([y,x] ++ post)) a t l
  h₁ : uAtlas.Room (pre ++ ([x,y] ++ post)) l s
  h₂ : uAtlas.Room (pre ++ ([y,x] ++ post)) l s

namespace Locket
variable (D : Locket p k σ n)

abbrev src := D.pre ++ ([D.x,D.y] ++ D.post)
abbrev dst := D.pre ++ ([D.y,D.x] ++ D.post)

abbrev H : SlotLevel D.src := ⟨_,_,_,_,D.m₁,D.h₁⟩
abbrev L : SlotLevel D.dst := ⟨_,_,_,_,D.m₂,D.h₂⟩

abbrev scene := uGear.bottleGD p k σ D.h₁ D.h₂

abbrev hue : EStamp D.scene :=
  uGear.sepia p k σ D.h₁ D.h₂ (D.m₁.pos.trans_le D.m₁.le) D.ry

abbrev fst := (uGear.equivariant_fst p k σ D.h₁ D.h₂).map
abbrev snd := (uGear.equivariant_snd p k σ D.h₁ D.h₂).map

abbrev seat := uGear.seat p k σ D.pre [D.x,D.y] [D.y,D.x] D.post D.a D.t D.l
abbrev rim := uGear.rim p k σ D.pre [D.x,D.y] [D.y,D.x] D.post D.a D.t D.l
abbrev spoke := uGear.spoke p k σ D.m₁ D.m₂

abbrev spin : D.scene.Action D.seat :=
  (uGear.equivariant_seat p k σ D.m₁ D.h₁ D.h₂).onRelative

lemma rim_eqv : D.spin.Equivariant (D.H.ribbon p k σ) D.fst D.rim where
  over x := congrArg (·.app x) (uGear.rim_pb ..).w
  act _ _ _ := (uGear.equivariant_rim ..).act ..

lemma spoke_eqv : D.spin.Equivariant (D.L.ribbon p k σ) D.snd D.spoke where
  over x := congrArg (·.app x) (uGear.spoke_pb ..).w
  act _ _ _ := (uGear.equivariant_spoke ..).act ..

abbrev scope := palette.action D.spin Unit

abbrev stamp := D.hue.pull D.scope.map

omit [Finite E] in
lemma rim_pb : IsPullback D.rim D.seat (D.H.spine p k σ) (uGear.fst ..) :=
  uGear.rim_pb ..

lemma spoke_pb : IsPullback D.spoke D.seat (D.L.spine p k σ) (uGear.snd ..) :=
  uGear.spoke_pb ..

variable [ChowBM k] [Biv (Space k)] [TrayAPI p k n E]

abbrev cameo : Node k where
  space := palette D.seat Unit
  gd := D.scope.gd
  cap := palette.cap D.seat Unit
  closed := by
    rw [← palette.cap_bank (D.H.colorable p k σ) D.rim_pb Unit]
    exact (D.H.closed_cape ..).preimage (continuous_ptMap _)
  stable := palette.stable_cap _ _

def east : D.cameo.Map (D.H.plate p k σ) where
  f := palette.bank (D.H.colorable p k σ) D.rim_pb Unit
  map := (palette.bank_equivariant _ D.rim_pb D.rim_eqv _).map
  sub := (palette.cap_bank ..).subset

lemma east_strict : D.east.Strict := palette.cap_bank ..

lemma east_arr :
    D.east.map.arr ≫ (D.H.tray p k σ Unit).map.arr = D.scope.map.arr ≫ D.fst.arr :=
  rfl

def west : D.cameo.Map (D.L.plate p k σ) where
  f := palette.bank (D.L.colorable p k σ) D.spoke_pb Unit
  map := (palette.bank_equivariant _ D.spoke_pb D.spoke_eqv _).map
  sub := (palette.cap_bank ..).subset

lemma west_strict : D.west.Strict := palette.cap_bank ..

lemma west_arr :
    D.west.map.arr ≫ (D.L.tray p k σ Unit).map.arr = D.scope.map.arr ≫ D.snd.arr :=
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Locket
