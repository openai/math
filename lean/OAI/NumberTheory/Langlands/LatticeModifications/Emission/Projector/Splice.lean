module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Strip
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Rig

/-!
# Strips for rigging

A splice just records chosen matches of stamps and reels (from `Sync`).
It gives strips to compare the full packets and the action of
test arrows and seed arrows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector

open _root_.CategoryTheory PIT Filter DG

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable (P : Projector x y b)
variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {T : Type} [SmallCategory T] {r : Rig x eff T} {s : Rig y eff T}

structure Splice (r : Rig x eff T) (s : Rig y eff T) where
  u : P.Band
  stamp : Strip u r.stamp s.stamp
  pair (i) (hi : u.atRow i) : Pair (u.foot i hi).grade T
  left (i hi) : (pair i hi).left = r.reel.frame i (x.v.mask i)
  right (i hi) : ∀ᶠ j in (b.over i).f,
    (pair i hi).right j = s.reel.frame j (y.v.mask j)

variable {P}

theorem Sync.splice (h : P.Sync r s) (g : P.scope.Whole) :
    Nonempty (P.Splice r s) := by
  unfold Sync at h
  obtain ⟨v,hv⟩ : ∃ v : I → Prop,
      (∀ᶠ i in x.U.f, v i) ∧
      ∀ i, v i → ∀ hi, let F := P.scope.foot i hi
        (∃ m : F.lens.Pkt Grade, m.left = r.stamp i ∧
          ∀ᶠ j in (b.over i).f, m.right j = s.stamp j) ∧
        Match F.grade (r.reel.frame i (x.v.mask i))
          (fun j => s.reel.frame j (y.v.mask j)) :=
    ⟨_,h,fun _ hv => hv⟩
  let u : P.Band := ⟨fun i => P.scope.good i ∧ v i,
    fun _ hi => hi.1, Eventually.and g hv.1⟩
  choose pkt l r' using fun i (hi : u.atRow i) => (hv.2 i hi.2 hi.1).1
  choose pair l' r'' using fun i (hi : u.atRow i) => (hv.2 i hi.2 hi.1).2
  exact ⟨⟨u,⟨pkt,l,r'⟩,pair,l',r''⟩⟩

namespace Splice
variable (m : P.Splice r s)

@[instance_reducible]
def reel (t : T) : Strip m.u (r.reel.packet t) (s.reel.packet t) where
  pkt i hi := (m.pair i hi).packet t
  left i hi := congrArg (fun f => f.packet t) (m.left i hi)
  right i hi := by
    filter_upwards [m.right i hi] with j he
    exact congrArg (fun f => f.packet t) he

omit [Serre.Available] in
private theorem map_heq {B : Bench} {R : Graded B.N Grade} {F G : Frame B R T}
    (h : F = G) {t t'} (f : t ⟶ t') : F.map f ≍ G.map f := by
  subst h
  rfl

theorem reel_trades {t t'} (f : t ⟶ t') :
    (m.reel t).Trades (m.reel t') (r.reel.map f) (s.reel.map f) := by
  refine Eventually.of_forall fun i hi => ?_
  refine ⟨_,_, (m.pair i hi).rel f, map_heq (m.left i hi) f, ?_⟩
  filter_upwards [m.right i hi] with j he
  exact map_heq he f

@[instance_reducible]
def strip (c : Grain (fun _ : I => K)) (t : T) :=
  (m.stamp.mul (m.u.seed c)).mul (m.reel t)

theorem strip_trades (c : Grain (fun _ : I => K)) {t t'} (f : t ⟶ t') :
    (m.strip c t).Trades (m.strip c t')
      ((r.reel.map f).wl (r.stamp.mul (x.grain c).box))
      ((s.reel.map f).wl (s.stamp.mul (y.grain (rep b.base c)).box)) :=
  (m.reel_trades f).wl (m.stamp.mul (m.u.seed c))

theorem strip_tolls {c d} {f : x.Arrow c d} (a : P.Sale f) (t : T) :
    (m.strip c t).Tolls (m.strip d t)
      ((f.shoot.mx.wl r.stamp).wr (r.reel.packet t))
      ((a.den.shoot.mx.wl s.stamp).wr (s.reel.packet t))
      ((a.num.shoot.mx.wl s.stamp).wr (s.reel.packet t)) :=
  ((m.u.tolls_sale a).wl m.stamp).wr (m.reel t)

theorem strip_id (c : Grain (fun _ : I => K)) (t : T) :
    (m.strip c t).Trades (m.strip c t)
      (((Shoot.id _ (x.grain c)).mx.wl r.stamp).wr (r.reel.packet t))
      (((Shoot.id _ (y.grain (rep b.base c))).mx.wl s.stamp).wr (s.reel.packet t)) :=
  ((m.u.trades_id c).wl m.stamp).wr (m.reel t)

end Splice
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
