module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.WireSys.WireBasic
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Taking mounts on the neutral wire bus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.MountOp

open scoped Ac
open ArithmeticIntersections

variable {R : Arith} {S : Static} (b : MountOp S R)

abbrev spark (i : Alphabet) := (b.r.neutral i).inN

@[instance_reducible]
def nLift {X Y : R.N} (f : IsoA (R.nIncl X) (R.nIncl Y)) : IsoA X Y where
  hom := f.hom
  inv := f.inv
  hom_inv := f.hom_inv
  inv_hom := f.inv_hom

variable [R.NeutralTensor]

@[instance_reducible]
def bus : SGFun finiteKit.groupoid R.N.core where
  obj := b.spark
  map e := nLift (b.r.bus.map e)
  mul i j := nLift (b.r.bus.mul i j)
  unit := nLift b.r.bus.unit
  map_id i := IsoA.ext (let h := congrArg IsoA.hom (b.r.bus.map_id i); h)
  map_seq f g := IsoA.ext (let h := congrArg IsoA.hom (b.r.bus.map_seq f g); h)
  mul_nat f g := IsoA.ext (let h := congrArg IsoA.hom (b.r.bus.mul_nat f g); h)
  assoc i j k := IsoA.ext (let h := congrArg IsoA.hom (b.r.bus.assoc i j k); h)
  braid i j := IsoA.ext (let h := congrArg IsoA.hom (b.r.bus.braid i j); h)
  lunit i := IsoA.ext (let h := congrArg IsoA.hom (b.r.bus.lunit i); h)
  runit i := IsoA.ext (let h := congrArg IsoA.hom (b.r.bus.runit i); h)

abbrev joiner (i j : Alphabet) : IsoA (b.spark i ⊗ₒ b.spark j) (b.spark (i.prod j)) :=
  b.bus.mul i j

abbrev name {i j : Alphabet} (g : i.Gate j) : IsoA (b.spark i) (b.spark j) :=
  b.bus.map g

variable (W : WireSys R.N) {i j k : Alphabet}

def coach (p : Port i j) : W.pred (b.spark i) → W.pred (b.spark j) :=
  W.ten.port (p.bind b.bus)

theorem coach_refl (x : W.pred (b.spark i)) : b.coach W (.refl i) x = x := by
  rw [coach,Port.bind_refl]
  exact W.ten.port_refl x

theorem coach_trans (p : Port i j) (q : Port j k) (x) :
    b.coach W (p.trans q) x = b.coach W q (b.coach W p x) := by
  rw [coach,Port.bind_trans]
  exact W.ten.port_trans _ _ x

theorem coach_gate (g : i.Gate j) (x) :
    b.coach W g.port x = W.map (b.name g).hom x := by
  rw [coach,Port.bind_gate]
  exact W.ten.port_ofIso _ x

theorem coach_left (i j : Alphabet) (x) :
    b.coach W (.left i j) x = W.map (b.joiner i j).hom (W.ten.cyl (b.spark j) x) := by
  rw [coach,Port.bind_left,W.ten.port_mk]; rfl

theorem coach_right (i j : Alphabet) (x) :
    b.coach W (.right i j) x = W.map (b.joiner i j).hom (W.ten.lcyl (b.spark i) x) := by
  rw [coach,Port.bind_right,W.ten.port_mk]
  change W.map ((tBraid ..).hom ≫ₐ _) _ = _
  rw [PP.map_seq]; rfl

theorem coach_top (p : Port i j) : b.coach W p ⊤ = ⊤ := W.ten.port_top _
theorem coach_bot (p : Port i j) : b.coach W p ⊥ = ⊥ := W.ten.port_bot _
theorem coach_sup (p : Port i j) (x y) : b.coach W p (x ⊔ y) = b.coach W p x ⊔ b.coach W p y :=
  W.ten.port_sup _ _ _
theorem coach_inf (p : Port i j) (x y) : b.coach W p (x ⊓ y) = b.coach W p x ⊓ b.coach W p y :=
  W.ten.port_inf _ _ _

variable (mass : ∀ i, W.mass (b.spark i) = 1)
include mass

theorem rk_coach (p : Port i j) (x) : rk (b.coach W p x) = rk x := by
  obtain ⟨k,g,rfl⟩ := p.exists_gate
  rw [coach_trans,coach_gate,coach_left, RankPP.rk_map_hom, RankPP.rk_map_hom,
    W.rk_cyl, mass, mul_one]

theorem rk_coach_inf [W.Independent] {p : Port i k} {q : Port j k}
    (h : p.Apart q) (x y) :
    rk (b.coach W p x ⊓ b.coach W q y) = rk x * rk y := by
  calc _ = rk (b.coach W ((Port.left i j).trans h.pair) x ⊓
            b.coach W ((Port.right i j).trans h.pair) y) := by rw [h.left_pair, h.right_pair]
       _ = _ := by
          rw [coach_trans, coach_trans, ← coach_inf, rk_coach _ _ mass, coach_left,
            coach_right, ← PP.map_hom_inf, RankPP.rk_map_hom]
          exact W.rk_rect x y

end OAI.NumberTheory.Langlands.GaloisReciprocity.MountOp
