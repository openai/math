module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Window.ConcertSolve

/-!
# Meetings of close frames lift along small data changes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F} {Q : Osc F}

namespace Shape.Pass

variable {c r δ : ℝ}

lemma pos (h : S.Pass c) : 0 < c := (by
  have p : 0 < (R.p : ℝ) := by linarith [R.p_ge]
  positivity : (0 : ℝ) < 10*(R.p : ℝ)^2).trans_le h.prime

lemma window (h : S.Pass c) (hr : 0 ≤ r) (hδ : 0 < δ)
    (ht : C.TagsNear C' (δ+c*r)) :
    Scene.Window C C' c (.const (δ+c*r)) r :=
  ⟨h,.const (add_pos_of_pos_of_nonneg hδ (mul_nonneg h.pos.le hr)),
    fun _ _ => lt_add_of_pos_left _ hδ, hr,
    fun i j => (Scene.tagsNear_iff_mer _).mp ht ⟨i,j⟩⟩

end Shape.Pass

namespace Scene
open MerTune

structure MerTune.Rendezvous (u : C.MerTune Q) (v : C'.MerTune Q)
    (d : S.Depths) (r : ℝ) : Prop where
  kick : u.data.Kick v.data d (4*R.p*r)
  touch : u.Touch v

variable {c r : ℝ} {d : S.Depths} (w : Window C C' c d r)
  {u : C.MerTune Q} {v : C'.MerTune Q}

namespace MerTune

lemma Rendezvous.mono (h : u.Rendezvous v d r) {s} (le : r ≤ s) :
    u.Rendezvous v d s :=
  ⟨⟨fun i j => (h.kick.before i j).mono (by gcongr),fun i =>
    (h.kick.last i).mono (by gcongr)⟩, h.touch⟩


lemma Rendezvous.map (h : u.Rendezvous v d r) {Q' : Osc F} (f : Q.Hom Q') :
    (u.map f).Rendezvous (v.map f) d r :=
  ⟨⟨fun i j => (h.kick.before i j).map _ f.wb_bound,fun i =>
    (h.kick.last i).map _ f.wb_bound⟩,h.touch.map f⟩

lemma Agrees.touch {δ} (h : u.Agrees v δ) (hu : u.Soft r) (hδ : r < δ) :
    u.Touch v :=
  fun i => ⟨δ-r,sub_pos.mpr hδ,(h.close i).beat (hu.close i) (by linarith) (by linarith)⟩

end MerTune

namespace Window
include w

lemma rendezvous (hu : u.Soft r) {q} (le : q ≤ r)
    {m : S.Matrices Q.WB} (hm : u.data.Kick m d (4*R.p*q)) :
    ∃ v : C'.MerTune Q, u.Rendezvous v d q ∧ v.data = m := by
  have k : u.data.Kick m d (4*R.p*r) :=
    ⟨fun i j => (hm.before i j).mono (by gcongr),fun i => (hm.last i).mono (by gcongr)⟩
  obtain ⟨v,_,hv,rfl⟩ := w.solve hu k
  exact ⟨v,⟨hm,hv⟩,rfl⟩

lemma concert (hu : u.Soft r) (h : u.Rendezvous v d r) :
    u.Concert v d (6*(R.p : ℝ)^2*r) :=
  w.concert_of_touch hu h.touch h.kick

lemma le : 6*(R.p : ℝ)^2*r + r ≤ c*r := by
  linarith [w.bound,w.p_sq,w.le_p,w.nonneg]

end Window


namespace Window
variable {δ : ℝ} (a : Window C C' c (.const (δ+c*r)) r) (hu : u.Size r)
include a hu

lemma agrees (h : u.Rendezvous v (.const (δ+c*r)) r) : u.Agrees v δ := by
  have H := a.concert hu.soft h
  have le₁ : δ ≤ δ+c*r - 4*R.p*r - r := by
    linarith [a.le,a.p_sq,a.p_nonneg]
  have le₂ : δ ≤ δ+c*r - 6*(R.p : ℝ)^2*r - r := by linarith [a.le]
  exact ⟨fun ⟨i,j⟩ => (a.tag i j).trans (Real.exp_le_exp.mpr <| neg_le_neg <|
      le_add_of_nonneg_right (mul_nonneg a.toPass.pos.le a.nonneg)),
    fun i j => ((h.kick.before i j).agrees (hu.data.before i j)).mono le₁,
    fun i => ((h.kick.last i).agrees (hu.data.last i)).mono le₁,
    fun i => ((H.close i).agrees (hu.close i)).mono le₂,
    fun ⟨i,j⟩ => ((H.tail i j).agrees (hu.soft.tail i j)).mono le₂⟩

lemma kick (hδ : 0 < δ) {m} (hm : u.data.Agrees m (δ+c*r)) :
    u.data.Kick m (.const (δ+c*r)) (4*R.p*r) :=
  have nn : 0 ≤ δ+c*r - 4*R.p*r := by linarith [a.le,a.p_sq,a.p_nonneg,a.nonneg]
  have le : δ+c*r - 4*R.p*r + r ≤ δ+c*r := by linarith [a.le_p,a.nonneg]
  ⟨fun i j => (hm.before i j).beat (hu.data.before i j) nn le,
    fun i => (hm.last i).beat (hu.data.last i) nn le⟩


lemma of_agrees (hδ : 0 < δ) (h : u.Agrees v (δ+c*r)) :
    u.Rendezvous v (.const (δ+c*r)) r :=
  ⟨a.kick hu hδ ⟨h.before,h.last⟩, h.touch hu.soft (by linarith [a.le,a.p_sq,a.p_nonneg])⟩

lemma motion_solve (hδ : r < δ) {m} (hm : u.data.Agrees m (δ+c*r)) :
    ∃! v : C'.MerTune Q, u.Agrees v δ ∧ v.data = m := by
  obtain ⟨v,h,rfl⟩ := a.rendezvous hu.soft le_rfl (a.kick hu (a.nonneg.trans_lt hδ) hm)
  exact ⟨v, ⟨a.agrees hu h,rfl⟩,
    fun _ ⟨k,e⟩ => ((k.touch hu.soft hδ).symm.trans h.touch).rigid e⟩

end Window
end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

