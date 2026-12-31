module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BeatLang

/-!
# Bounds on meromorphic panel frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F} {Q : Osc F}


open MerTune
variable {c r : ℝ} {d : S.Depths} (w : Window C C' c d r)
  {u : C.MerTune Q} {v : C'.MerTune Q}

lemma overTag_close {k : S.Panel} {s : ℝ}
    (h : ‖(C.tag k).mer - (C'.tag k).mer‖ ≤ Real.exp (-s)) :
    ‖(C.overTag Q k).mer - (C'.overTag Q k).mer‖ ≤ Real.exp (-s) := by
  have e (C : Scene S F) : (C.overTag Q k).mer = Q.incl.wb (C.tag k).mer :=
    (Q.incl.wb_of _).symm
  rw [e,e,← map_sub]
  exact (Q.incl.wb_bound _).trans h

include w in
lemma Window.diag (i j) :
    (((S.profile i).step j).diag ((C.merTags Q i).z j)).Beat
      (((S.profile i).step j).diag ((C'.merTags Q i).z j))
      (d i ((S.profile i).outIdx j)) :=
  (Step.agrees_diag _ (overTag_close (Q := Q) (w.tag i j))).beat
    (Step.pole_diag ..) ((w.native i).pos _).le (by simp)

namespace MerTune

lemma Size.soft (h : u.Size r) : u.Soft r :=
  ⟨h.nonneg,h.close, fun i j => h.tail ⟨i,j⟩⟩

lemma Soft.post (h : u.Soft r) (i j) : ((u i).post j).Pole r := by
  rw [Tags.Framed.post_eq_tail]
  exact ((h.tail i j).mul (Step.pole_diag ..)).mono (by simp)


lemma Soft.lat (h : u.Soft r) (i j) : ((u i).latFrame j).Pole (R.p*r) := by
  cases j using Fin.cases with
  | zero =>
    rw [Tags.Framed.latFrame_zero]
    exact pole_F _ _ (h.close i)
  | succ j =>
    exact (h.post i (.inl j)).mono (le_mul_of_one_le_left h.nonneg (by linarith [R.p_ge]))

lemma Soft.prev (h : u.Soft r) (i j) : ((u i).prev j).Pole (R.p*r) := by
  cases j with
  | inl => exact h.lat i _
  | inr => exact Gauge.Pole.one.mono (mul_nonneg (Nat.cast_nonneg _) h.nonneg)

namespace Concert

variable {e : ℝ}

lemma prev (h : u.Concert v d e) (hd : d.Native) (i j) :
    ((u i).prev j).Beat ((v i).prev j) (d i ((S.profile i).outIdx j) - e) := by
  cases j with
  | inl j => exact (h.lat i _).mono (sub_le_sub_right ((hd i).leg j) _)
  | inr j => exact Gauge.Beat.refl 1 _

lemma touch (h : u.Concert v d e) (he : ∀ i j, e < d i j) : u.Touch v :=
  fun i => ⟨_,sub_pos.mpr (he i _),h.close i⟩

lemma soft (h : u.Concert v d e) (hu : u.Soft r) : v.Soft r :=
  ⟨hu.nonneg,fun i => (h.close i).bound (hu.close i), fun i j => (h.tail i j).bound (hu.tail i j)⟩


lemma kick (h : u.Concert v d e) (hu : u.Soft r) (hd : d.Native)
    {k} (le : e + 2*(R.p*r) ≤ k) (hk : ∀ i j, k ≤ d i j) : u.data.Kick v.data d k := by
  refine ⟨fun i j => (Gauge.beat_ofWB ..).mp ?_,fun i => (Gauge.beat_ofWB ..).mp ?_⟩
  · exact (h.prev hd i j).cancel_left (h.tail i j) (hu.prev i j)
      (sub_nonneg.mpr (hk ..)) (by linarith)
  · apply (h.lat i (Fin.last _)).cancel_left _ (hu.lat i _)
      (sub_nonneg.mpr (hk ..)) (by linarith)
    exact (show (u i).close = _ from (u i).close_eq) ▸
      (show (v i).close = _ from (v i).close_eq) ▸ (h.close i)

lemma map {Q' : Osc F} (h : u.Concert v d e) (f : Q.Hom Q') :
    (u.map f).Concert (v.map f) d e := by
  refine ⟨fun i => (h.close i).map _ f.mf_bound, ?_, ?_, ?_⟩
  · intro i j
    rw [MerTune.map,MerTune.map,Tags.Framed.map_latFrame,Tags.Framed.map_latFrame]
    exact (h.lat i j).map _ f.mf_bound
  · intro i j
    rw [MerTune.map,MerTune.map,Tags.Framed.map_tail,Tags.Framed.map_tail]
    exact (h.tail i j).map _ f.mf_bound
  · intro i j
    rw [MerTune.map,MerTune.map,Tags.Framed.map_post,Tags.Framed.map_post]
    exact (h.post i j).map _ f.mf_bound

end Concert


lemma Soft.map {Q' : Osc F} (h : u.Soft r) (f : Q.Hom Q') :
    (u.map f).Soft r := by
  refine ⟨h.nonneg,fun i => (h.close i).map _ f.mf_bound,fun i j => ?_⟩
  rw [MerTune.map,Tags.Framed.map_tail]
  exact (h.tail i j).map _ f.mf_bound

lemma Soft.mono (h : u.Soft r) {s} (le : r ≤ s) : u.Soft s :=
  ⟨h.nonneg.trans le,fun i => (h.close i).mono le,fun i j => (h.tail i j).mono le⟩

end MerTune

lemma Window.room6 (w : Window C C' c d r) (i j) :
    6*(R.p : ℝ)^2*r < d i j := by
  linarith [w.room i j,w.bound,w.p_sq,w.p_nonneg]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
