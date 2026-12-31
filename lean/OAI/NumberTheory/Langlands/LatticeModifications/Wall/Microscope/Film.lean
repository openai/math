module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope.Dust
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope.Adapter
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns

/-! Integral local presentations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope

open Exchange
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {X Y : Slip F.K}

def Film (u : C.MerTune (Q X)) (f : X →ₐ[F.K] Y) (v : C.Tune (Q Y)) : Prop :=
  ∀ i, (v.mer i).string = (u.map (res f) i).string

private lemma lat_touch {u : C.MerTune (Q X)} (h : ∀ i, ∃ d, u.Attached i d)
    (i j) : Touchable ((u i).string.lat j) := by
  induction j using Fin.reverseInduction with
  | last =>
    obtain ⟨d,hd⟩ := h i
    have e : d.start = (u i).string.lat (Fin.last _) := hd.trans (u i).mk_close
    rw [← e]; exact touch_start d
  | cast j ih =>
    exact ih.step (t := C.tag ⟨i,.inl j⟩) (((u i).string.leg j).rev)

private def Request (u : C.MerTune (Q X)) (f : X →ₐ[F.K] Y) (i : R.I) :
    (S.profile i).Vertex ⊕ (S.profile i).Panel → Prop
  | .inl j => Coset.HasMatch (pull f ((u i).string.lat j))
  | .inr j => Match ((S.profile i).step j) (C.tag ⟨i,j⟩)
      (pull f ((u i).string.prev j)) (pull f ((u i).string.post j))

private lemma gather_request {u : C.MerTune (Q X)} (h : ∀ i, ∃ d, u.Attached i d) :
    X.Locally fun _ f => ∀ i j, Request u f i j := by
  let J := Σ i, (S.profile i).Vertex ⊕ (S.profile i).Panel
  suffices X.Locally fun _ f => ∀ j : J, Request u f j.1 j.2 from
    this.mono fun _ _ hf i j => hf ⟨i,j⟩
  refine gather (fun (j : J) _ f => Request u f j.1 j.2) ?_ ?_
  · rintro ⟨i,j|j⟩ Y f
    · exact lat_touch h i j _ f
    · refine touch_step (t := C.tag ⟨i,j⟩) ((u i).string.modifies j) ?_ f
      cases j
      · exact lat_touch h i _
      · apply touch_of_has
        exact ⟨Coset.mk _ 1, by rw [Coset.toMer_mk,map_one]; rfl⟩
  · rintro ⟨i,j|j⟩ Y f hf Z g
    · simp only [Request,pull_comp] at *
      exact has_pull hf g
    · simp only [Request,pull_comp] at *
      exact hf.map g

private lemma present {u : C.MerTune (Q X)} (f : X →ₐ[F.K] Y) (i)
    (h : ∀ j, Request u f i j) :
    ∃ y : (C.overTags (Q Y) i).String,
      Tags.String.map (C.toMer (Q Y) i) y =
        Tags.String.map (C.merTagsHom (res f) i) (u i).string := by
  let x := Tags.String.map (C.merTagsHom (res f) i) (u i).string
  have lat (j) : ∃ L, Coset.toMer L = x.lat j := h (.inl j)
  choose L hL using lat
  have aux (j) : ∃ M, Coset.toMer M = x.aux j ∧
      ((S.profile i).step (.inr j)).Modifies ((C.overTags (Q Y) i).z (.inr j))
        (Coset.mk _ 1) M := by
    obtain ⟨N,M,hn,hm,h⟩ := h (.inr (.inr j))
    have : N = Coset.mk _ 1 := Coset.toMer_injective (by
      rw [hn,Coset.toMer_mk,map_one,Tags.String.prev,pull,Coset.map_mk,map_one])
    exact ⟨M,hm,this ▸ h⟩
  choose M hM ha using aux
  refine ⟨⟨L,M,?_,?_,ha⟩, Tags.String.ext (funext hL) (funext hM)⟩
  · have e := (C.toMer (Q Y) i).coset_twist (L (Fin.last _))
    apply Coset.toMer_injective
    rw [hL,x.start,← hL]
    exact e.symm
  · intro j
    obtain ⟨N,N',hn,hn',h⟩ := h (.inr (.inl j))
    rw [Coset.toMer_injective ((hL j.castSucc).trans hn.symm),
      Coset.toMer_injective ((hL j.succ).trans hn'.symm)]
    exact h

theorem local_film {u : C.MerTune (Q X)} (h : ∀ i, ∃ d, u.Attached i d) :
    X.Locally fun _ f => ∃ v, Film u f v := by
  refine (gather_request h).mono fun Y f hf => ?_
  choose y hy using fun i => present f i (hf i)
  choose v hv using fun i => Tags.Framed.string_surjective (y i)
  refine ⟨v,fun i => ?_⟩
  unfold Scene.Tune.mer Scene.MerTune.map
  rw [Tags.Framed.map_string,Tags.Framed.map_string,hv,hy]
