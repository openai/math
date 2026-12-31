module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vase
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Winter
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Lifts
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Decode
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Footprint
import OAI.NumberTheory.Langlands.LatticeModifications.Single.FootprintComp

/-!
# Comparison certificates across a path

Composition of price comparisons, footprint comparisons and record
transfers along the same arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open ArithmeticIntersections Arith Supply Solo Single DG _root_.CategoryTheory

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S} {I : Type} {U : UFrame I}

namespace Edge

open ArithmeticShtukas

/-- Base data shared along the path. -/
structure Rail (W : Palace S) where
  P : Stay W
  g : Rise P.l Unit
  t : Terrain P.l (fun _ => g.y ())

abbrev rail (H : Station W U) : Rail W := ⟨H.P, H.g, H.t⟩

variable (b : Rail W)

abbrev Rail.p := b.P.pulp b.t

abbrev Rail.star := W.hall.globe b.P.seat.dress

abbrev Rail.Pad (U : UFrame I) := (b.P.seat.script.theme I).Pad U

abbrev Rail.venue (c : Seal.Mode) (A : Face) (i : b.Pad U) :=
  (b.star.years I).venue U c A i.data

/-- A station at this rail (compare `Plaza.Station`, `Plaza.Vineyard`). -/
structure Node (b : Rail W) (U : UFrame I) where
  θ : Choreo.Tune b.P.l (b.g.y ())
  K : Set S.clock.Color
  salon : Moray.Salon b.g
  a : ℚ
  i : b.Pad U
  r : Cuisine.Recipe U ((b.P.seat.years I).lamp i.data) (Anchor.Plaque S)

abbrev node (H : Station W U) : Node (rail H) U :=
  ⟨H.θ, H.K, H.salon, H.a, H.i, H.r⟩

variable {b}

abbrev Node.h (J : Node b U) : Station W U :=
  ⟨b.P, b.g, ⟨b.t, J.θ, J.K, J.salon, J.a⟩, J.i, J.r⟩

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab in
/-- One-slot price credentials. Also see `Thin.panel_lift` for lift existence. -/
structure Fare (b : Rail W) (c : Seal.Mode) (A B : Face) (i j : b.Pad U)
    (g : (b.venue c A i).C ⟶ (b.venue c B j).C) : Prop where
  thin : b.p.Thin A B
  winter : Winter b.star c b.p.ask A B b.P.face i j g
  shows {z w} (hz : z ∈ A.cone.tube) (hw : w ∈ B.cone.tube)
    (r : b.p.panels A (re z) = b.p.panels B (re w))
    (s : b.p.panels A (im z) = b.p.panels B (im w)) :
    g.Shows ((b.venue c A i).P.price z) ((b.venue c B j).P.price w) 1

omit [VelocityKit.{0}] in
lemma Fare.trans {c : Seal.Mode} {A B C : Face} {i₀ i₁ i₂ : b.Pad U}
    {f : (b.venue c A i₀).C ⟶ (b.venue c B i₁).C}
    {g : (b.venue c B i₁).C ⟶ (b.venue c C i₂).C}
    (p : Fare b c A B i₀ i₁ f) (q : Fare b c B C i₁ i₂ g) :
    Fare b c A C i₀ i₂ (f ≫ g) where
  thin := by
    refine ⟨p.thin.sub.trans q.thin.sub, p.thin.slots.trans q.thin.slots, ?_⟩
    obtain ⟨x, y, h, e⟩ := p.thin.axes
    obtain ⟨z, k, d⟩ := q.thin.hem h
    exact ⟨x, z, k, e.trans d⟩
  winter := p.winter.trans q.winter
  shows hz hw r s := by
    obtain ⟨v, hv, r', s'⟩ := p.thin.panel_lift hz
    simpa only [one_mul] using (p.shows hz hv r' s').trans
      (q.shows hv hw (r'.symm.trans r) (s'.symm.trans s))

abbrev Node.vy (J : Node b U) (c : Seal.Mode) := b.venue c J.h.G J.i
abbrev Node.vx (J : Node b U) (c : Seal.Mode) := b.venue c J.h.F J.i

/-- Comparison credentials. Used for chains of changes through served stations.
This predicate doesn't try to record all the agreements along such a chain
(e.g. equality of hubs), nor is it meant to characterize these chains. -/
structure Crossing (D : Daylight S) (r : Wall.Reservoir) (C : Worth.Patch S)
    (c : Seal.Mode) (J H : Node b U)
    (gy : (J.vy c).C ⟶ (H.vy c).C) (gx : (J.vx c).C ⟶ (H.vx c).C) : Prop where
  m_eq : J.h.m = H.h.m
  kappa_eq : J.h.κ = H.h.κ
  fareY : Fare b c J.h.G H.h.G J.i H.i gy
  fareX : Fare b c J.h.F H.h.F J.i H.i gx
  systems (e : H.h.spool) : Nonempty (H.h.Y c e) ∧ Nonempty (H.h.X c e)
  footprint {e : H.h.spool} (y' : J.h.Y c e) (x' : J.h.X c e)
      (y : H.h.Y c e) (x : H.h.X c e) :
    Footprint y' x' y x gy gx (J.h.dealAt C.area y' x') (H.h.dealAt C.area y x)
  decode (keep : J.h.G = H.h.G)
      {e' : J.h.spool} (y' : J.h.Y c e') {e : H.h.spool} (y : H.h.Y c e)
      {ψ : (H.vy c).C.Obj → ℂ} (isCharge : IsCharge (C := (H.vy c).C.triCat) ψ)
      (p : H.h.Pulse) (Ω L) :
    J.h.Decode D r p y' (gy.pull ψ) Ω L ↔ H.h.Decode D r p y ψ Ω L

theorem Crossing.trans {D : Daylight S} {r : Wall.Reservoir} {C : Worth.Patch S}
    {c : Seal.Mode} {J K H : Node b U}
    {fy : (J.vy c).C ⟶ (K.vy c).C} {fx : (J.vx c).C ⟶ (K.vx c).C}
    {gy : (K.vy c).C ⟶ (H.vy c).C} {gx : (K.vx c).C ⟶ (H.vx c).C}
    (a : Crossing D r C c J K fy fx)
    (d : Crossing D r C c K H gy gx) :
    Crossing D r C c J H (fy ≫ gy) (fx ≫ gx) where
  m_eq := a.m_eq.trans d.m_eq
  kappa_eq := a.kappa_eq.trans d.kappa_eq
  fareY := a.fareY.trans d.fareY
  fareX := a.fareX.trans d.fareX
  systems := d.systems
  footprint {e} y₁ x₁ y₃ x₃ := by
    obtain ⟨⟨y₂⟩, ⟨x₂⟩⟩ := a.systems e
    exact (a.footprint y₁ x₁ y₂ x₂).trans (d.footprint y₂ x₂ y₃ x₃)
  decode keep {e'} y₁ {e} y₃ {ψ} hψ p Ω L := by
    have eq : K.h.G = H.h.G :=
      Finset.Subset.antisymm d.fareY.thin.sub (keep ▸ a.fareY.thin.sub)
    obtain ⟨y₂⟩ := (a.systems e).1
    rw [hψ.pull_comp]
    exact (a.decode (keep.trans eq.symm) y₁ y₂ (hψ.pull gy) p Ω L).trans
      (d.decode eq y₂ y₃ hψ p Ω L)

end Edge
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
