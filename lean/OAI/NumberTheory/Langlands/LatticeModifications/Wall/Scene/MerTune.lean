module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.WallTune

/-!
# Meromorphic framed families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (C : Scene S F) (Q : Osc F)

def merTags (i : R.I) : Tags (S.profile i) Q.WB Q.MF :=
  Tags.mer _ R.σ (fun j => C.overTag Q ⟨i,j⟩)

def MerTune := (i : R.I) → (C.merTags Q i).Framed

def toMer (i : R.I) : Tags.Hom (C.overTags Q i) (C.merTags Q i) :=
  Tags.toMer ..

variable {Q} {Q' Q'' : Osc F}

def merTagsHom (f : Osc.Hom Q Q') (i : R.I) :
    Tags.Hom (C.merTags Q i) (C.merTags Q' i) :=
  Tags.merHom _ _ f.bound (fun _ => C.w_overTag f _)

variable {C}

namespace MerTune

def atSlot (x : C.MerTune Q) (i : R.I) : (C.merTags Q i).Framed := x i
def data (x : C.MerTune Q) : S.Matrices Q.WB := fun i => (x i).data
def close (x : C.MerTune Q) : R.I → Gauge R.n R.E Q.MF := fun i => (x i).close

@[ext] lemma ext {x y : C.MerTune Q} (h : x.data = y.data) (k : x.close = y.close) :
    x = y :=
  funext fun i => Tags.Framed.ext (congrFun h i) (congrFun k i)

def map (f : Osc.Hom Q Q') (x : C.MerTune Q) : C.MerTune Q' :=
  fun i => (x i).map (C.merTagsHom f i)

variable (f : Osc.Hom Q Q') (g : Osc.Hom Q' Q'') (x : C.MerTune Q)

lemma data_map : (x.map f).data = Matrices.map f.wb x.data := rfl
lemma close_map (i) : (x.map f).close i = Gauge.map f.mf (x.close i) := rfl

lemma map_comp : x.map (g.comp f) = (x.map f).map g := by
  apply ext
  · rw [data_map, data_map, data_map, f.wb_comp]; rfl
  · funext i
    rw [close_map, close_map, close_map, f.mf_comp]; rfl

@[simp] lemma map_id : x.map (.id _) = x := by
  apply ext
  · rw [data_map, Osc.Hom.wb_id]; rfl
  · funext i
    rw [close_map, Osc.Hom.mf_id]; rfl

end MerTune

namespace Tune

def mer (x : C.Tune Q) : C.MerTune Q :=
  fun i => (x i).map (C.toMer Q i)

lemma data_mer (x : C.Tune Q) : x.mer.data = Matrices.map WB.of x.data := rfl
lemma close_mer (x : C.Tune Q) (i) : x.mer.close i = Gauge.map MF.of (x.close i) := rfl

lemma mer_map (f : Osc.Hom Q Q') (x : C.Tune Q) : (x.map f).mer = x.mer.map f := by
  apply MerTune.ext
  · rw [data_mer, data_map, MerTune.data_map, data_mer, ← Matrices.map_comp, ← Matrices.map_comp]
    rw [show f.wb.comp WB.of = WB.of.comp f.w from RingHom.ext f.wb_of]
  · funext i
    rw [close_mer, close_map, MerTune.close_map, close_mer]
    ext; exact (f.mf_of _).symm

end Tune
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
