module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
public import OAI.NumberTheory.Langlands.LatticeModifications.Delta

/-! # Gleanings at a slot year -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory Supply PIT Emission Cuisine DG

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
variable [Serre.Available.{0}]

namespace Stand

abbrev bill := (x.stage U).bill F m

abbrev test := (bill x U F m).test

abbrev coeff := bowl U (x.lamp m)

abbrev venue := x.venue U .direct F m

abbrev gen := (x.scene U F m).gen .direct

abbrev Gleaner := Mint (coeff x U m)

abbrev look (D : Gleaner x U m) :=
  (bill x U F m).studio.look D F.cone .direct

abbrev see (D : Gleaner x U m) (p : (test x U F m).Packet) :
    (venue x U F m).C.Obj ⥤ D.metal.C.Obj :=
  (look x U F m D).h ⋙ ((test x U F m).atPacket _ p).h

/-- The frame (draw) attached to a look. -/
abbrev Draw (D : Gleaner x U m) :=
  ((bill x U F m).roll.post D.up).Frame
    (((gen x U F m).post (look x U F m D).h).post ((test x U F m).observe _))

variable {x U F m} {D : Gleaner x U m}

abbrev take (r : Draw x U F m D) (v) (p)
    (h : (bill x U F m).roll.live v p) :
    (see x U F m D p).obj ((gen x U F m).obj v) ≅
      D.up.obj (meal U (x.lamp m) ((bill x U F m).plate v p.val).box) :=
  (r.vertex v).iso p h



variable {M : Type} [GeneralizedBooleanAlgebra M]

variable (x U m)

/-- The standard receipt of the recipe at Ω (assembled, when valid). -/
abbrev due (r : Recipe U (x.lamp m) M) (Ω : M) (ℓ : Qty) (b : Batch (x.machine m).N) :
    Row M (coeff x U m).C where
  src := meal U (x.lamp m) b
  tgt := (collect Ω (r.k ℓ b)).obj
  cash := (collect Ω (r.k ℓ b)).β

/-- Earned on a sky point, aligned after the supplied tape. -/
def Earns (F : Face) (r : Recipe U (x.lamp m) M) (Ω : M)
    (R : Row M (venue x U F m).C.Obj) (v)
    (a : R.src ⟶ (gen x U F m).obj v) (p : (test x U F m).Packet)
    (ℓ : Qty) (b : Batch (x.machine m).N)
    (f : Tape (x.machine m) ((bill x U F m).plate v p.val).box b) : Prop :=
  ∃ h, ∀ D : Gleaner x U m, D.Good 1 → ∀ e : Draw x U F m D,
  ∃ i : R.map (see x U F m D p) ≅ (due x U m r Ω ℓ b).map D.up,
    i.hom.src =
      (see x U F m D p).map a ≫ (take e v p h).hom ≫
        D.up.map (mealMap U (x.lamp m) f)

end Stand

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
