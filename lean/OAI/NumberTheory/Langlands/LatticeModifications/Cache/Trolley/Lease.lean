module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube

/-! # Positive lease readings -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory Supply PIT Emission Cuisine DG

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

namespace Trolley

variable {h : Perch x U F G m} {M : Type}
variable (t : Trolley h M) (v : h.seed) (p : h.tX.Packet) (q : h.tY.Packet)

abbrev wx (h : Perch x U F G m) (v : h.seed) (p : h.tX.Packet) :=
  Freight.stack h.billX.stamp.batch v.grain.box p.val.box

abbrev wy :=
  Freight.stack h.billY.stamp.batch t.sat.box q.val.box

abbrev joint :=
  (wx h v p).mul (t.wy q)

abbrev label : Qty :=
  v.grain.width + p.val.tag.width + (t.moon.width + q.val.tag.width)

abbrev landY := Freight.load (wx h v p) t.sat

abbrev landX := Freight.load (t.wy q) v.grain

abbrev cubeY : Tape (x.machine m)
    (Freight.stack h.billY.stamp.batch (t.landY v p).box q.val.box)
    (t.joint v p q) :=
  Freight.cube false _ _ _ _

abbrev cubeX : Tape (x.machine m)
    (Freight.stack h.billX.stamp.batch (t.landX v q).box p.val.box)
    (t.joint v p q) :=
  Freight.cube true _ _ _ _

end Trolley




namespace Trolley

variable {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
variable (t : Trolley h M) (v : h.seed) (p : h.tX.Packet) (q : h.tY.Packet)

abbrev HereY := h.hedgeY.Grown (t.landY v p)

abbrev HereX := h.hedgeX.Grown (t.landX v q)

abbrev inY (e : t.HereY v p) : h.billY.seeds.Obj :=
  (⟨_, e⟩, 0)

abbrev inX (e : t.HereX v q) : h.billX.seeds.Obj :=
  (⟨_, e⟩, 0)

open Stand

structure LeaseY (r : Row M h.Y.Obj) where
  here : t.HereY v p
  iso : r.src ≅ (gen h.ey U G m).obj (t.inY v p here)
  earns (q : _) : t.HotY q →
    Earns h.ey U m G t.recipe t.Ω r _ iso.hom q
      (t.label v p q) (t.joint v p q) (t.cubeY v p q)

structure LeaseX (r : Row M h.X.Obj) where
  here : t.HereX v q
  iso : r.src ≅ (gen h.ex U F m).obj (t.inX v q here)
  earns (p : _) : t.HotX v p →
    Earns h.ex U m F t.recipe t.Ω r _ iso.hom p
      (t.label v p q) (t.joint v p q) (t.cubeX v p q)

structure Rented : Prop where
  Y (v : _) (p : _) : t.HotX v p → ∃ r, Nonempty (t.LeaseY v p r)
  X (v : _) (q : _) : t.HotY q → ∃ r, Nonempty (t.LeaseX v q r)

end Trolley

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
