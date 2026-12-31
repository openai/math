module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Oscillator
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Matrices
public import OAI.NumberTheory.Langlands.LatticeModifications.WittMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MapFramed

/-!
# Integral framed families

Framed strings over a perfect spectral algebra. Analyticity amounts to
being over the completed perfection of a strict affinoid algebra. These
families will in particular be used for constant-reduction arcs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F)
  (Q : Osc F)

def overTag (j : S.Panel) : Tag R.p Q.B :=
  (C.tag j).map Q.incl.ball Q.incl.depthBound

def overTags (i : R.I) : Tags (S.profile i) Q.W Q.Frame :=
  Tags.ofTag _ R.σ fun j => C.overTag Q ⟨i,j⟩

@[simp] lemma overTag_osc (j : S.Panel) : C.overTag F.osc j = C.tag j := rfl

lemma overTags_osc (i : R.I) : C.overTags F.osc i = C.tags i := rfl

/-- Integral framed family. -/
def Tune := (i : R.I) → (C.overTags Q i).Framed

variable {Q} {Q' Q'' : Osc F}

lemma w_overTag (f : Osc.Hom Q Q') (j) :
    f.w (C.overTag Q j).α = (C.overTag Q' j).α :=
  congrArg (fun g => Osc.Hom.w g (C.tag j).α) f.comp_incl

def overTagsHom (f : Osc.Hom Q Q') (i : R.I) :
    Tags.Hom (C.overTags Q i) (C.overTags Q' i) :=
  Tags.wittHom _ f.depthBound fun _ => C.w_overTag f _

variable {C}

namespace Tune


def atSlot (x : C.Tune Q) (i : R.I) := x i

def ofFramed (x : C.Framed) : C.Tune F.osc := x
def toFramed (x : C.Tune F.osc) : C.Framed := x

def data (x : C.Tune Q) : S.Matrices Q.W := fun i => (x i).data
def close (x : C.Tune Q) : R.I → Gauge R.n R.E Q.Frame := fun i => (x i).close

@[ext] lemma ext {x y : C.Tune Q} (h : x.data = y.data) (k : x.close = y.close) :
    x = y :=
  funext fun i => Tags.Framed.ext (congrFun h i) (congrFun k i)

def map (f : Osc.Hom Q Q') (x : C.Tune Q) : C.Tune Q' :=
  fun i => (x i).map (C.overTagsHom f i)

lemma data_map (f : Osc.Hom Q Q') (x : C.Tune Q) :
    (x.map f).data = Matrices.map f.w x.data := rfl

lemma close_map (f : Osc.Hom Q Q') (x : C.Tune Q) (i) :
    (x.map f).close i = Gauge.map f.frame (x.close i) := rfl

lemma map_comp (f : Osc.Hom Q Q') (g : Osc.Hom Q' Q'') (x : C.Tune Q) :
    x.map (g.comp f) = (x.map f).map g :=
  ext rfl (funext fun i =>
    congrArg (fun a => Gauge.map a (x.close i)) (f.frame_comp g))

@[simp] lemma map_id (x : C.Tune Q) : x.map (.id _) = x :=
  ext rfl (funext fun i =>
    congrArg (fun a => Gauge.map a (x.close i)) Osc.Hom.frame_id)

def const (Q : Osc F) (x : C.Framed) : C.Tune Q :=
  map Q.incl (ofFramed x)

@[simp] lemma map_const (f : Osc.Hom Q Q') (x : C.Framed) :
    map f (const Q x) = const Q' x := by
  rw [const, ← map_comp, Osc.Hom.comp_incl]; rfl

lemma const_osc (x : C.Framed) : const F.osc x = ofFramed x :=
  map_id _

@[simp] lemma toFramed_const (x : C.Framed) : (const F.osc x).toFramed = x :=
  congrArg toFramed (const_osc x)

end Tune

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
