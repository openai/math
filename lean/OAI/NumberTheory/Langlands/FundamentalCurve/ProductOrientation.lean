module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductImage

/-! Pullback on the orientation line of the curve. -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites
variable {k : Type} [CommRing k] {D : Display k} {G : Type} [Group G]
  {S : Deck D G} {R : Type} [Field R]
  {A C B : D.Testᵒᵖ ⥤ ModuleCat.{1} R}

def Deck.Down.byMove (a : S.Down A) (g : G) : (S.move g).functor.op ⋙ A ⟶ A :=
  mkAppm (a.move g) fun _ _ f => a.natural g f

variable [IsSite D]

/-- Pullback on cohomology using the deck action. -/
def Deck.Down.moveH (a : S.Down A) (g : G) : H1 D.J A →ₗ[R] H1 D.J A :=
  H1.map (S.move g).liftsCovers (a.byMove g)

theorem SES.Action.moveH_boundary [CharZero R] {e : SES D.J A C B} (t : e.Action S)
    (g x) : t.a.moveH g (e.boundary x) = e.boundary (t.b.pull g x) :=
  e.natural e _ (t.a.byMove g) (t.c.byMove g) (t.b.byMove g)
    (fun X => t.i (S.shift' g X)) (fun X x => (t.p (S.shift' g X) x).symm) x

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo

open Analysis.Langlands

attribute [local instance low] InnerProductSpace.complexToReal
open Sites Forms HeckeLFunctions HeckeLFunctions.Lift TimeGroup

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
  (s : Solo G S l deg)
variable [HaveOmega k] [IsSite D]
include s

theorem move_delta (z x) :
    s.equivariance.a.moveH z (s.delta x) = s.delta (pull G H z x) :=
  (s.equivariance.moveH_boundary ..).trans (congrArg _ (s.equivariant z x))

theorem move_star (z) :
    s.equivariance.a.moveH z s.starBase = scale z • s.starBase := by
  have e : normalized G H z (s.tuning ⊤) = (s.tuning ⊤).val :=
    (s.tuning ⊤).property ⟨z, trivial⟩
  rw [starBase, s.move_delta, ← map_smul]
  congr 1
  nth_rw 2 [← e]
  rw [normalized_eq]
  exact (smul_inv_smul₀ (scale_ne_zero z) _).symm

omit [HaveOmega k] in
/-- The complex bilinear form used in flow duality is read from the connecting
product via the quaternionic structure and the orientation class.
The real part determines it by complex linearity. -/
theorem read_omega (x y : H) :
    s.delta (PSquare.mul ℝ (H.quat.J x) y,0) = (H.quat.omega x y).re • s.starBase := by
  rw [s.base_inner, H.quat.omega_apply]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
