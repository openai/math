module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ChasePath
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Flat
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Path.PathCont
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof

/-!
# Proof of motion
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Shape Scene
variable {R : Roster} {S : Shape R} {c : ℝ}

private lemma bounds [MatchAPI] (h : S.Pass c) : MotionBounds S c where
  pos := h.pos
  solve hr hδ ht _ hm := (h.window hr.nonneg (hr.nonneg.trans_lt hδ) ht).motion_solve hr hδ hm
  shadow hr hδ hu := by
    have w := h.window hr.nonneg hδ hu.tagsNear
    have k := w.of_agrees hr hδ hu
    obtain ⟨y,rfl⟩ := Path.realize k.touch
    exact ⟨y,w.shadows hr k,rfl⟩
  perturb hr hδ ht _ _ hw := by
    have w := h.window hr.nonneg hδ ht
    obtain ⟨y,k,e⟩ := w.chase_path hr.soft hw
    exact ⟨y,w.shadows hr k,e⟩

private lemma near [MatchAPI] {F : FieldOver R.toGround} {C C' : Scene S F}
    {δ} (hδ : 0 < δ) (ht : C.TagsNear C' δ) (x : C.Strings) :
    ∃ y : C'.Strings, CrossNear (.const δ) x y := by
  choose t et using fun i => Tags.Framed.string_surjective (x i)
  let u : C.Tune F.osc := t
  have hx : u.mer.Attests x := by
    rw [← show u.toFramed.strings = x from funext et]
    exact u.attests

  obtain ⟨c,h⟩ := S.exists_pass
  have w := h.window (r := 0) le_rfl hδ (C' := C') (C := C) (by simpa using ht)
  obtain ⟨v,k,-⟩ := w.rendezvous u.size_mer.soft le_rfl (m := u.mer.data)
    ⟨fun _ _ => .refl ..,fun _ => .refl ..⟩
  obtain ⟨y,hy⟩ := k.touch.attests hx
  exact ⟨y,Depths.const_shift_sub δ (c*0) ▸ w.crossNear u.size_mer.soft k hx hy⟩

public theorem motionAPI : MotionAPI := by
  let := matchAPI
  refine ⟨fun S => S.exists_pass.imp (fun _ => bounds),Path.tube_cont,?_,near⟩
  intro R S F C C' A _ _ _ _ _ _ x δ hδ ht z t hw
  obtain ⟨_,h⟩ := S.exists_pass
  obtain ⟨y,k,e⟩ := (bounds h).perturb (x := x.path) (C' := C') x.tune.size_mer hδ
    (by simpa using ht) (z := z) (w := t) (by simpa using hw)
  obtain ⟨b,rfl⟩ := FlatArc.of_agrees hδ k.agrees z
  exact ⟨b,k,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

