module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.ConcertBasic

/-!
# Solving the meromorphic closing equation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Window

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F} {Q : Osc F}


open Profile

variable {c r : ℝ} {d : S.Depths} (w : Window C C' c d r)
  {u : C.MerTune Q} {v : C'.MerTune Q}

variable {m : S.Matrices Q.WB} (hu : u.Soft r) (hm : u.data.Kick m d (4*R.p*r))
  {e : ℝ} (le : 6*(R.p : ℝ)*r ≤ e) (room : ∀ i j, e ≤ d i j)

section

include w hu hm le room

omit w in
private lemma tail_step (i j)
    {y} (hy : ((u i).prev j).Beat y (d i ((S.profile i).outIdx j) - e)) :
    ((u i).tail j).Beat (y * Gauge.map MF.ofWB ((m i).before j))
      (d i ((S.profile i).outIdx j) - e) :=
  hy.mul ((Gauge.beat_ofWB ..).mpr (hm.before i j)) (hu.prev i j)
    (sub_nonneg.mpr (room ..)) (by linarith)

omit hm in
private lemma post_step (i j)
    {y} (hy : ((u i).tail j).Beat y (d i ((S.profile i).outIdx j) - e)) :
    ((u i).post j).Beat (y * ((S.profile i).step j).diag ((C'.merTags Q i).z j))
      (d i ((S.profile i).outIdx j) - e) := by
  rw [Tags.Framed.post_eq_tail]
  exact hy.mul (w.diag i j) (hu.tail i j)
    (sub_nonneg.mpr (room ..)) (by linarith [w.p_nonneg,w.le_p])


private lemma pass (i) {s} (hs : ((C.merTags Q i).F (u i).close).Beat s (d i (.inl 0)-e))
    (j) :
    ((u i).latFrame j).Beat
      (s * (VertexData.map MF.ofWB (m i)).travel (C'.merTags Q i).z j)
      (d i (.inl j)-e) := by
  induction j using Fin.induction with
  | zero =>
    rwa [Tags.Framed.latFrame_zero,VertexData.travel_zero,mul_one]
  | succ j ih =>
    rw [VertexData.travel_succ,VertexData.move,VertexData.before_map,
      ← mul_assoc,← mul_assoc]
    exact w.post_step hu le room i (.inl j) (tail_step hu hm le room i _
      (ih.mono (sub_le_sub_right ((w.native i).leg j) _)))

private lemma first_trip (i) :
    (u.close i).Beat
      ((C'.merTags Q i).F (u.close i) * (C'.merTags Q i).trip (m i))
      (d i (.inl (Fin.last _))-e) := by
  rw [Tags.trip,VertexData.trip,← mul_assoc,VertexData.last_map]
  nth_rw 1 [MerTune.close,(u i).close_eq]
  exact (w.pass hu hm le room i (.refl ..) _).mul ((Gauge.beat_ofWB ..).mpr (hm.last i))
    (hu.lat i _) (sub_nonneg.mpr (room ..)) (by linarith)

end

include w hu

private lemma final_pass (hm : u.data.Kick v.data d (4*R.p*r))
    (hc : ∀ i, (u.close i).Beat (v.close i) (d i (.inl (Fin.last _)) - 6*R.p*r)) :
    u.Concert v d (6*(R.p : ℝ)^2*r) := by
  set a := 6*(R.p : ℝ)*r
  set b := 6*(R.p : ℝ)^2*r
  have le : a ≤ b := by unfold a b; linarith [w.p_sq]
  have room i j : b ≤ d i j := (w.room6 i j).le
  have lat i j : ((u i).latFrame j).Beat ((v i).latFrame j) (d i (.inl j) - b) := by
    apply w.pass hu hm le room
    have pos := sub_pos.mpr (le.trans_lt (w.room6 i (.inl (Fin.last _))))
    exact (beat_F C i (hc i) pos).mono (by unfold a b; linarith [(w.native i).cut])
  have prev i j : ((u i).prev j).Beat ((v i).prev j) (d i ((S.profile i).outIdx j) - b) := by
    cases j with
    | inl j => exact (lat i _).mono (sub_le_sub_right ((w.native i).leg j) _)
    | inr => exact Gauge.Beat.refl 1 _
  refine ⟨fun i => (hc i).mono (by gcongr), lat,
    fun i j => tail_step hu hm le room i j (prev i j),fun i j => ?_⟩
  rw [(v i).post_eq_tail]
  exact w.post_step hu le room i j (tail_step hu hm le room i j (prev i j))


include hm in
lemma solve :
    ∃ v : C'.MerTune Q, u.Concert v d (6*(R.p : ℝ)^2*r) ∧ u.Touch v ∧ v.data = m := by
  have room i j : 6*(R.p : ℝ)*r < d i j := by linarith [w.room6 i j,w.p_sq]
  choose y hy ey using fun i => (beat_solve C' i (sub_pos.mpr (room ..))
    (w.first_trip hu hm le_rfl (fun i j => (room i j).le) i)).exists
  let v : C'.MerTune Q := fun i => ⟨m i,y i,ey i⟩
  exact ⟨v,w.final_pass hu hm hy,fun i => ⟨_,sub_pos.mpr (room ..),hy i⟩,rfl⟩

lemma concert_of_touch (ht : u.Touch v) (hm : u.data.Kick v.data d (4*R.p*r)) :
    u.Concert v d (6*(R.p : ℝ)^2*r) := by
  obtain ⟨z,hz,h,e⟩ := w.solve hu hm
  rwa [← (h.symm.trans ht).rigid e]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Window
