module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Eyelet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Recognizing the stationary-packet transition via the oar
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory DG PIT Supply Emission Filter Bench

private lemma same_wl {I : Type} {N : Machine I} {U : UFrame I}
    {a : Grain N.N} {b c : ∀ i, N.N i}
    {g l : ∀ i, (N.bench i).Arr (b i) (c i)}
    (agree : ∀ᶠ i in U.f, g i = l i) :
    Shoot.Same U
      (Shoot.fromWire N (a.wr b) (a.wr c) rfl (fun i => (N.bench i).A.wl (a.aux i) (g i)))
      (Shoot.fromWire N (a.wr b) (a.wr c) rfl (fun i => (N.bench i).A.wl (a.aux i) (l i))) :=
  agree.mono fun i eq => by
    unfold Shoot.val Shoot.fromWire
    beta_reduce
    erw [eq]

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

variable {h : Perch x U F G m} {M : Type} {t : Trolley h M}
    {v w : h.seed}

lemma Perch.id_drive (e : h.Edge v w) (p : h.tX.Packet) :
    h.drive e p p (.id _ _) = (h.tread e p).tape (x.viewer m).mask := by
  unfold drive
  dsimp only
  rw [MX.wl_id, MX.seq_id]

namespace Trolley.Friendly

variable [Rollout.Tools] [GeneralizedBooleanAlgebra M]
    {n : Nick M h.X h.Y} {p : h.tX.Packet}
    (f : t.Friendly n p)

lemma support_weft (hv : t.HotX v p) (hw : t.HotX w p) (e : h.Edge v w) :
    Thread.Supported h.hedgeX.region (f.weft hv hw e) := by
  exact e.legal.supports.mono fun i hi =>
    (Rollout.Tools.facts _ i (h.billX.stamp.batch i)).support
      (e.shoot.val i) (p.val.box i) hi

variable {k : h.hedgeY.Oar}

set_option backward.isDefEq.lazyProjDelta false in
lemma roll_weft (mo : t.Eligible) (still : h.Still k)
    (lock : Rivet (Stand.gen h.ey U G m))
    (hv : t.HotX v p) (hw : t.HotX w p) (e : h.Edge v w)
    {r : h.hedgeY.Arrow (t.landY v p) (t.landY w p)}
    (hr : r.shoot = Freight.toll (h.drive e p p (.id _ _)) t.sat) :
    (Stand.gen h.ey U G m).map (k.edge (star mo) _ _ (f.weft hv hw e)) =
      Stand.mapGrain h.ey U G m (f.lease v hv).here (f.lease w hw).here r := by
  have eq : ∀ᶠ i in U.f, k.move (f.weft hv hw e) i = f.weft hv hw e i :=
    ((f.support_weft hv hw e).and still).mono fun _ a => a.1.fix a.2
  let l : h.billY.seeds.edge (t.inY v p (f.lease v hv).here)
      (t.inY w p (f.lease w hw).here) :=
    @Graph.BoxEdge.horizontal h.hedgeY.grove.graph (relief h.billY.edict.head.eff)
      (t.inY v p (f.lease v hv).here).1 (t.inY w p (f.lease w hw).here).1 r (0 : Idle)
  suffices d : Shoot.Same U
      (Shoot.fromWire _ (t.landY v p) (t.landY w p) rfl (fun i =>
        ((x.machine m).bench i).A.wl _ (k.move (f.weft hv hw e) i))) r.shoot from
    lock.same (f := k.edge (star mo) _ _ (f.weft hv hw e))
      (g := l) d
  rw [hr, Perch.id_drive]
  exact same_wl (a := t.sat) eq

end Trolley.Friendly
end OAI.NumberTheory.Langlands.LatticeModifications.Cache
