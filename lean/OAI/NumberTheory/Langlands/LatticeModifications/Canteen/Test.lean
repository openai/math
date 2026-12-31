module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Harvest

/-!
# A recipe for comparing vertical charges: tests

The argument will compare charges by slicing both the central
(with directions) and the joint space, and using a common
proper correspondence of slices. Away from the special
fiber, on the open where no displacement panel is zero,
it's a coordinate change; every direction is determined
and the displacement is used for the satellite variables.
The formulas here let the caller relate the vertical divisors
using only comparisons of valuations, in matching coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall Shape Lintel MeasureTheory
variable {R : Roster} {S : Shape R} {I : Type}

structure Stripe (b : Badge S (baseAlg R.k)) (D : Setting R) where
  good : Set D.Stone
  mask : LocallyConstant D.Stone ℝ
  binary (d) : mask d = 0 ∨ mask d = 1
  hit (d) : mask d = 1 → ∃ j ∈ b.stabilizer, MulOpposite.op j • d ∈ good

/-- Vertical discount, nominal fee divisor, special-fiber class. -/
structure Ticket {O : Layer S} (X : Farm O) where
  D : VDivR X.param
  fee : VDivR X.param
  net : EPicR X.special.gd

namespace Ticket
variable {O : Layer S} {X : Farm O} (t : Ticket X)

def cash (C : X.Crop) : ℝ :=
  ∑ i, (C.row i).eval t.D * C.load t.net i

def plain : Fee X.special.space :=
  RealCoeff.map (EPic.forget _) (t.net + X.cl t.fee)

structure Fits (π : X.space ⟶ O.space) (b : I → Badge S (baseAlg R.k)) : Prop where
  eff : VDivR.Eff t.D
  rational : RealCoeff.Rational t.fee
  covers (a : X.param.Touch) :
    0 < a.eval t.D → ∃ i, a.A.center ((π ≫ O.base).app a.x) ∈ (b i).canopy O.level

end Ticket

def post {O : Layer S} {D : Setting R} (r : Reading D O)
    (b : Badge S (baseAlg R.k)) (d : D.Stone) : O.space.Pt :=
  bpt (here (O.spIncl.app (r.lands b d)))

def side {A : R.Alg} {l : ℕ∞} (c : Bool) (x : S.duo.atlas l A) :
    S.atlas l A := fun i => x (c, i)

local instance {A : R.Alg} {l : ℕ∞} : Group (S.atlas l A) :=
  inferInstanceAs (Group (S.Matrices _))

variable {f : Fan S} {O : Layer S} {P : Layer S.duo} {D : Setting R} {D' : Setting R.duo}

structure Juniper (J : f.Jib)
    (X : Farm O) (X' : Farm P)
    (π : X.space ⟶ O.space) (π' : X'.space ⟶ P.space)
    (view : X.space ⟶ f.yacht)
    (b : Badge S (baseAlg R.k)) (p : O.space.Pt) (p' : P.space.Pt) where
  a : X.param.Touch
  y : X'.space a.A.R
  hy : X'.param.val y ≠ 0
  norm_y : a.A.val (a.A.ι (X'.param.val y)) = 1
  same : X.t.app a.x = X'.t.app y
  through : a.A.center (π.app a.x) = p
  through' : a.A.center (π'.app y) = p'
  u : f.yachtOpen.space a.A.R
  eq_u : view.app a.x = f.yachtOpen.ι.app u
  z : R.meadow S.Rung a.A.R
  plumb : (π ≫ O.base).app a.x = (riser (b.low O.level)).app z
  left : side false ((π' ≫ P.base).app y) = (riser (b.low P.level)).app z
  right : side true ((π' ≫ P.base).app y) = (riser (b.low P.level)).app z *
    (S.reedRise P.level).app (J.delta.app u)
  origin : a.A.center z = bpt (earth _ _)
  delta : a.A.center (J.delta.app u) = bpt (earth _ _)
  e (j : S.Panel) : ((f.yachtEll j).pull f.yachtOpen.ι).Frame u
  nonzero (j) : (e j).coeff ((J.v j).eval u) ≠ 0

variable {X : Farm O} {X' : Farm P}

namespace Juniper
variable {J : f.Jib} {π : X.space ⟶ O.space} {π' : X'.space ⟶ P.space}
    {view : X.space ⟶ f.yacht}
    {b : Badge S (baseAlg R.k)} {p : O.space.Pt} {p' : P.space.Pt}
    (q : Juniper J X X' π π' view b p p')

def a' : X'.param.Touch :=
  ⟨q.a.A, q.y, q.hy, q.norm_y⟩

def depth (j : S.Panel) : ℝ :=
  q.a.A.val (q.a.A.ι ((q.e j).coeff ((J.v j).eval q.u)))

end Juniper

/-- Input data and tests for the cost comparison. -/
structure Survey (J : f.Jib) (r : Reading D O) (r' : Reading D' P)
    (π : X.space ⟶ O.space) (π' : X'.space ⟶ P.space)
    (view : X.space ⟶ f.yacht)
    (b : I → Badge S (baseAlg R.k)) (b' : I → Badge S.duo (baseAlg R.k))
    (s : ∀ i, Stripe (b' i) D')
    (t : Ticket X) (t' : Ticket X') (k : S.Panel → ℚ) (C : ℚ) : Prop where
  fits : t.Fits π b
  fits' : t'.Fits π' b'
  nonneg (j) : 0 ≤ k j
  plain : ∃ c : ℝ, t.plain = send (X.spIncl ≫ view)
    (c • issue f.yachtLine - ∑ j, (k j : ℝ) • issue (f.yachtEll j))
  plain' : t'.plain = 0
  weak : t.net ∈ X.special.gd.weak
  safe (a : X.param.Touch) :
    0 < a.eval t.D →
      a.A.center (view.app a.x) ∉ f.yachtU.zeroSet ∧
      ∀ j, a.A.center (view.app a.x) ∈ (J.V j).zeroSet
  lit (i d) (a : X'.param.Touch) :
    0 < a.eval t'.D → a.A.center (π'.app a.x) = post r' (b' i) d → (s i).mask d = 1
  compare (i d) (d' : D'.Stone) (hd' : d' ∈ (s i).good)
      (q : Juniper J X X' π π' view (b i) (post r (b i) d) (post r' (b' i) d')) :
    q.a.eval t.D = q.a'.eval t'.D ∧
    (0 < q.a.eval t.D → q.a'.eval t'.fee - q.a.eval t.fee =
      C + ∑ j, (k j : ℝ) * q.depth j)

structure Belt
    (b : I → Badge S (baseAlg R.k)) (b' : I → Badge S.duo (baseAlg R.k))
    (s : ∀ i, Stripe (b' i) D')
    (O : Layer S) (P : Layer S.duo)
    (ν : LocallyConstant D.Stone ℝ →ₗ[ℝ] ℝ) (ν' : LocallyConstant D'.Stone ℝ →ₗ[ℝ] ℝ)
    (v : ℝ) : Prop where
  orchard : Orchard b O.level
  orchard' : Orchard b' P.level
  orchard'' : Orchard b P.level
  match_low (i c) : side c ((b' i).low P.level) = (b i).low P.level
  positive (i) : 0 < ν 1 / R.Haar.real (b i).stabilizer
  labels : Nonempty D.Stone
  size (i) : ν 1 / R.Haar.real (b i).stabilizer * v ≤
    ν' (s i).mask / R.duo.Haar.real (b' i).stabilizer

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
