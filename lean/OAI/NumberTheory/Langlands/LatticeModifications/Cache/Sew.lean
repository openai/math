module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Goods
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cloth
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano

/-!
# Recognition tests at a trolley

Post into a common directly complete venue. Provide a candidate comparison
on the raw hot cloth (one axis suffices for S) onto a bounded enhanced nick.
These data imply safety in the S case, and if safe, identify enhanced nicks.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open DG Filter _root_.CategoryTheory Emission Supply

namespace Drape

abbrev point (Z : DGCat.{0}) :
    Discrete Unit ⥤ Z.Obj ⥤ Z.Obj :=
  (Functor.const _).obj (𝟭 _)

abbrev pointHigh : Filter (Discrete Unit) := ⊤

abbrev lineHigh {ι : Type} (d : ι → ℕ) : Filter (Probe.Line ℚ d) :=
  atTop.map (Probe.bundle d)

variable {M : Type}

def Bound {X Z : DGCat.{0}} [Stable X] [Stable Z]
    (P : Price X.triCat) (Q : Price Z.triCat) (a : Nick M X Z) : Prop :=
  a.Both (fun f => P.MapBounded Q f.h)

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} [Serre.Available.{0}]
  (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)

abbrev rawGen :=
  (Shuttle.caught (x.garden U F m) (x.viewer m)).post (cpx.ι _)

end Drape


variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} [Serre.Available.{0}]
  {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
  {h : Perch x U F G m}
  {M : Type} [GeneralizedBooleanAlgebra M]

namespace Perch
variable (h)
abbrev net := h.hedgeX.grove.graph
abbrev rawGen : h.net.Rep h.R.Obj := Drape.rawGen h.ex U F m
abbrev posGen : h.net.Rep h.X.Obj := Stand.posGen h.ex U F m
end Perch

namespace Trolley
open Drape
variable (t : Trolley h M)

abbrev SPlane {d : Unit → ℕ} {σ} (p : h.tX.Pencil d σ) :
    Cloth h.net (Probe.Line ℚ d) M h.Y where
  row v i := (t.hull.SAt (p.f.obj i)).eval (h.rawGen.obj v)
  thread _ _ _ f := (t.hull.S.src.ob _).h.map (h.tX.gen.map (p.f.map f))
  wire e i := (t.hull.SAt (p.f.obj i)).src.h.map (h.rawGen.map e)

abbrev TPlane (q : h.tY.Packet) : Cloth h.net (Discrete Unit) M h.X :=
  (t.hull.T q).sheet h.rawGen (point h.X)

end Trolley


namespace Trolley
open Drape

variable [RoofLaw] (t : Trolley h M)

structure Sewn : Prop where
  tieS {d : Unit → ℕ} {σ} (p : h.tX.Pencil d σ)
      (o : σ.origin = 0) (pos : ∀ c, 0 < σ.dir () c)
      {Z : DGCat.{0}} [Stable Z] (θ : h.Y ⟶ Z)
      (b : Nick M h.X (Probe.cat ℚ d Z))
      {z w} (hz : z ∈ F.cone.tube) (hw : w ∈ G.cone.tube)
      {Q : Price Z.triCat} (c : Q.DirectComplete)
      (display : (h.vY.P.price w).Display Q θ.h)
      (bound : ∀ i, b.Both (fun f =>
        (h.vX.P.price z).MapBounded Q (f.h ⋙ Probe.eval ℚ d Z i)))
      {s : Scanner Z} (good : s.Good)
      (fat : ((t.SPlane p).post θ.h).Fat t.Ω s (lineHigh d))
      (l : ((t.SPlane p).post θ.h).Patch (b.sheet h.posGen (Probe.panel ℚ d Z)) (lineHigh d)) :
      t.Safe ∧ Nonempty ((t.rack.SOn p.arm).post (θ.rep.post _) ≅ b)

  tieT (safe : t.Safe) (q) (hot : t.HotY q)
      {Z : DGCat.{0}} [Stable Z] (θ : h.X ⟶ Z)
      (b : Nick M h.X Z)
      {z w} (hz : z ∈ F.cone.tube) (hw : w ∈ F.cone.tube)
      {Q : Price Z.triCat} (c : Q.DirectComplete)
      (display : (h.vX.P.price w).Display Q θ.h)
      (bound : Bound (h.vX.P.price z) Q b)
      {s : Scanner Z} (good : s.Good)
      (fat : ((t.TPlane q).post θ.h).Fat t.Ω s pointHigh)
      (l : ((t.TPlane q).post θ.h).Patch (b.sheet h.posGen (point Z)) pointHigh) :
      Nonempty ((t.rack.T q).post θ.rep ≅ b)
  planeS (safe : t.Safe) {d : Unit → ℕ} {σ} (p : h.tX.Pencil d σ) :
      (t.SPlane p).Equal ((t.rack.SOn p.arm).sheet h.posGen (Probe.panel ℚ d h.Y))
  planeT (safe : t.Safe) (q) (hot : t.HotY q) :
      (t.TPlane q).Equal ((t.rack.T q).sheet h.posGen (point h.X))

end Trolley

class SewLaw : Prop where
  sew [RoofLaw]
    {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} [Serre.Available.{0}]
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    {h : Perch x U F G m} {p v} (valid : h.ValidAt p v)
    {M : Type} [GeneralizedBooleanAlgebra M] (t : Trolley h M)
    (realizes : t.Safe → t.Realizes t.rack) : t.Sewn

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
