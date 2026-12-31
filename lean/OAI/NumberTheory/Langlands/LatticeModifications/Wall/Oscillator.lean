module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
public import OAI.NumberTheory.Langlands.Witt.FrameFunctor

/-!
# Perfect spectral algebras for families

Fix an analytic field `F`. `Osc F` is the scalar algebra for a family.
Only the purely algebraic input (including normed rings) is used here;
the affinoid specialization is developed separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground}

structure Osc (F : FieldOver G) where
  B : Type
  [ring : NormedCommRing B]
  [ultra : IsUltrametricDist B]
  [one : NormOneClass B]
  [complete : CompleteSpace B]
  [alg : NormedAlgebra F.K B]
  [spec : NormPowClass B]
  [perf : PerfectRing B G.p]
  [kAlg : Algebra G.k B]
  [tower : IsScalarTower G.k F.K B]

attribute [instance] Osc.ring Osc.ultra Osc.one Osc.complete Osc.alg Osc.spec Osc.perf
  Osc.kAlg Osc.tower

abbrev FieldOver.osc (F : FieldOver G) : Osc F := { B := F.K }

namespace Osc

variable {F : FieldOver G} (Q : Osc F)

instance : Nontrivial Q.B := NormOneClass.nontrivial

instance : CharP Q.B G.p :=
  charP_of_injective_algebraMap (algebraMap F.K Q.B).injective _

abbrev ball := ↥(unitBall Q.B)
abbrev W := WittVector G.p Q.ball
abbrev Frame := Witt.Frame G.p Q.B

lemma norm_constant_le (x : G.k) : ‖algebraMap G.k Q.B x‖ ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply G.k F.K, norm_algebraMap']
  exact F.norm_constant_le x

instance : Algebra G.k (unitBall Q.B) :=
  ((algebraMap G.k Q.B).codRestrict (unitBall Q.B) Q.norm_constant_le).toAlgebra

instance : IsScalarTower G.k (unitBall Q.B) Q.B := .of_algebraMap_eq' rfl

/-- Norm-nonincreasing homomorphism of scalar algebras. -/
@[ext]
structure Hom (Q Q' : Osc F) where
  app : Q.B →ₐ[F.K] Q'.B
  bound (x) : ‖app x‖ ≤ ‖x‖

def incl : Hom F.osc Q where
  app := Algebra.ofId F.K Q.B
  bound x := (norm_algebraMap' Q.B x).le

namespace Hom

def id : Hom Q Q where
  app := AlgHom.id ..
  bound _ := le_rfl

variable {Q} {Q' Q'' : Osc F}

def comp (g : Hom Q' Q'') (f : Hom Q Q') : Hom Q Q'' where
  app := g.app.comp f.app
  bound x := (g.bound _).trans (f.bound x)

variable (f : Hom Q Q') (g : Hom Q' Q'')

@[simp] lemma comp_incl : f.comp Q.incl = Q'.incl :=
  Hom.ext (AlgHom.ext fun x => f.app.commutes x)

@[simp] lemma incl_osc : F.osc.incl = id _ := rfl

def ball : Q.ball →+* Q'.ball :=
  unitBall.map f.app.toRingHom f.bound

lemma depthBound : DepthBound G.p f.ball 1 :=
  DepthBound.of_le fun x => f.bound x

def w : Q.W →+* Q'.W := WittVector.map f.ball

def frame : Q.Frame →+* Q'.Frame := Frame.map f.ball f.depthBound

lemma ball_comp : (g.comp f).ball = g.ball.comp f.ball := rfl
lemma w_comp : (g.comp f).w = g.w.comp f.w := rfl

lemma frame_comp : (g.comp f).frame = g.frame.comp f.frame :=
  (Frame.map_eq (g.comp f).depthBound (g.depthBound.comp f.depthBound)).trans
    (Frame.map_comp g.depthBound f.depthBound)

lemma ball_id : (id Q).ball = RingHom.id _ := rfl
lemma w_id : (id Q).w = RingHom.id _ := rfl
lemma frame_id : (id Q).frame = RingHom.id _ := Frame.map_id

lemma frame_algebraMap (x : Q.W) :
    f.frame (algebraMap _ _ x) = algebraMap _ _ (f.w x) :=
  Frame.map_algebraMap f.depthBound x

def kBall : Q.ball →ₐ[G.k] Q'.ball :=
  { f.ball with commutes' := fun x => Subtype.ext ((f.app.restrictScalars G.k).commutes x) }

end Hom

end Osc
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
