module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher

/-!
# Fixed-packet friendly Nick

Data needed for width regularity from a voucher, *after* descent
to the X venue.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Filter Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

namespace Perch

variable (h : Perch x U F G m)

abbrev Xgen (v : h.seed) : h.X.Obj :=
  (Stand.posGen h.ex U F m).obj ⟨v.grain, v.grown⟩

abbrev Xmove {v w : h.seed} (e : h.Edge v w) : h.Xgen v ⟶ h.Xgen w :=
  Stand.mapGrain h.ex U F m v.grown w.grown e

end Perch

namespace Trolley

variable {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
  (t : Trolley h M)

structure Friendly (s : Nick M h.X h.Y) (p : h.tX.Packet) where
  lease (v : h.seed) : t.HotX v p → t.LeaseY v p (s.eval (h.Xgen v))
  move {v w : h.seed} (hv : t.HotX v p) (hw : t.HotX w p) (e : h.Edge v w) :
    ∃ r : h.hedgeY.Arrow (t.landY v p) (t.landY w p),
      r.shoot = Freight.toll (h.drive e p p (MX.id _ _)) t.sat ∧
      s.src.h.map (h.Xmove e) ≫ (lease w hw).iso.hom =
        (lease v hv).iso.hom ≫
          Stand.mapGrain h.ey U G m (lease v hv).here (lease w hw).here r

end Trolley

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
