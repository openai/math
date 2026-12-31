module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Oscillator

/-!
# Meromorphic coefficients in perfect spectral algebras
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {G : Ground} {F : FieldOver G} {Q Q' Q'' : Osc F}

abbrev Osc.WB (Q : Osc F) := Witt.WB G.p Q.B
abbrev Osc.MF (Q : Osc F) := Witt.MF G.p Q.B

namespace Osc.Hom

variable (f : Osc.Hom Q Q') (g : Osc.Hom Q' Q'')

def wb : Q.WB →+* Q'.WB :=
  Witt.WB.map G.p f.app.toRingHom f.bound

lemma wb_comp : (g.comp f).wb = g.wb.comp f.wb :=
  RingHom.ext (Witt.WB.map_comp _ f.bound _ g.bound)

lemma wb_id : (id Q).wb = .id Q.WB := RingHom.ext Witt.WB.map_id

lemma wb_bound (a) : ‖f.wb a‖ ≤ ‖a‖ := Witt.WB.norm_map_le _ f.bound a

lemma wb_of (a) : f.wb (Witt.WB.of a) = Witt.WB.of (f.w a) :=
  Witt.WB.map_of _ f.bound a

def mf : Q.MF →+* Q'.MF :=
  Witt.MF.map G.p f.app.toRingHom f.bound

lemma mf_comp : (g.comp f).mf = g.mf.comp f.mf :=
  RingHom.ext (Witt.MF.map_comp _ f.bound _ g.bound)

lemma mf_id : (id Q).mf = .id Q.MF := RingHom.ext Witt.MF.map_id

lemma mf_bound (a) : ‖f.mf a‖ ≤ ‖a‖ := Witt.MF.norm_map_le _ f.bound a

lemma mf_of (a) : f.mf (Witt.MF.of a) = Witt.MF.of (f.frame a) :=
  Witt.MF.map_of _ f.bound a

lemma mf_algebraMap (a : Q.WB) :
    f.mf (algebraMap _ _ a) = algebraMap _ _ (f.wb a) :=
  Witt.MF.map_ofWB _ f.bound a

end Osc.Hom

namespace Osc

variable (Q) in
def tag (t : Tag G.p F.K) : Tag G.p Q.B :=
  t.map Q.incl.ball Q.incl.depthBound

namespace Hom

variable (f : Osc.Hom Q Q') (t : Tag G.p F.K)

lemma w_tag : f.w (Q.tag t).α = (Q'.tag t).α :=
  congrArg (fun g => Osc.Hom.w g t.α) f.comp_incl

lemma wb_tag : f.wb (Q.tag t).mer = (Q'.tag t).mer := by
  rw [Tag.mer, wb_of, w_tag]; rfl

lemma mf_tag : Units.map f.mf.toMonoidHom (Q.tag t).merZ = (Q'.tag t).merZ := by
  apply Units.ext
  change f.mf (algebraMap Q.WB Q.MF (Q.tag t).mer) = _
  rw [mf_algebraMap, wb_tag]
  rfl

end Hom
end Osc
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
