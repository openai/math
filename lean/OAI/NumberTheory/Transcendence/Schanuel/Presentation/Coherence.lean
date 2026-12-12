module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorProduct

/-!
# Coherence of cell tensoring
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice
variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}
variable [Sound] [HasInterchange] {R S T : ThermalReg W.thermalScale}

open Circuit

namespace Cell

lemma push_swap (x : Cell W R) (y : Cell W S)
    (r : W.Fits (R.prod S).bulk (S.prod R).bulk) (h) :
    ((x.tensor y).val.rescale r).push _ (swapG : R ◇ S ⇝ _).mat h = (y.tensor x).val := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  rw [tensor_val hp hq ex ey, tensor_val hq hp ey ex, ← Rep.rescale_lat]
  exact Rep.push_track (fun i => PP.track_swap (p.pp i) (q.pp i)) h

lemma push_left (x : Cell W R)
    (r : W.Fits (unitR ◇ R).bulk R.bulk) (h) :
    (((cellO W unitR).tensor x).val.rescale r).push _ (leftG : _ ⇝ R).mat h = x.val := by
  obtain ⟨p,hp,ex⟩ := x.small
  rw [tensor_val (Rep.small_origin ..) hp rfl ex, ← Rep.rescale_lat, ← show p.lat = x.val from ex]
  exact Rep.push_track (fun i => PP.track_unit_left (p.pp i) 0) h

lemma push_right (x : Cell W R)
    (r : W.Fits (R ◇ unitR).bulk R.bulk) (h) :
    ((x.tensor (cellO W unitR)).val.rescale r).push _ (rightG : _ ⇝ R).mat h = x.val := by
  obtain ⟨p,hp,ex⟩ := x.small
  rw [tensor_val hp (Rep.small_origin ..) ex rfl, ← Rep.rescale_lat, ← show p.lat = x.val from ex]
  exact Rep.push_track (fun i => PP.track_unit_right (p.pp i) 0) h

lemma push_assoc (x : Cell W R) (y : Cell W S) (z : Cell W T)
    (r : W.Fits ((R ◇ S) ◇ T).bulk (R ◇ (S ◇ T)).bulk) (h) :
    (((x.tensor y).tensor z).val.rescale r).push _ (assocG : (R ◇ S) ◇ T ⇝ _).mat h =
      (x.tensor (y.tensor z)).val := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  obtain ⟨s,hs,ez⟩ := z.small
  rw [tensor_val (hp.prodR hq) hs (tensor_val hp hq ex ey).symm ez,
    tensor_val hp (hq.prodR hs) ex (tensor_val hq hs ey ez).symm, ← Rep.rescale_lat]
  exact Rep.push_track (fun i => PP.track_assoc (p.pp i) (q.pp i) (s.pp i)) h
