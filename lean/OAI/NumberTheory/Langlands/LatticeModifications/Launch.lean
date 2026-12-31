module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Hom.Present
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.BeatRender
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Attest

/-!
# Launching nearby actual points in a meromorphic presentation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Tags.String.represent {n : ℕ} {E : Type}
    {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {P : Profile n E}
    {D : Tags P A R} (x : D.String)
    (c : Gauge n E R) (hc : Coset.mk A c = x.lat (Fin.last _))
    (t : (i : P.Panel) → Gauge (P.size i) (P.Factors i) R)
    (ht : ∀ i, Coset.mk A (t i) = x.prev i ∧
      Coset.mk A (t i * (P.step i).diag (D.z i)) = x.post i) :
    ∃ y : D.Framed, y.string = x ∧ y.close = c ∧ y.tail = t := by
  have inj : ∀ {m} {F}, Function.Injective ((Hom.id D).coset (m := m) (F := F)) := by
    intro _ _ a b
    cases a; cases b
    exact id
  obtain ⟨y,h,e⟩ := (Hom.id D).present @inj x c hc t ht
  exact ⟨y,(map_id y.string).symm.trans h,e⟩

namespace Wall.Scene

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F} {Q : Osc F}

variable {c r : ℝ} {d : S.Depths} (w : Window C C' c d r)
  {u : C.MerTune F.osc} {v : C'.MerTune F.osc}
  {x : C.Strings} {y : C'.Strings}

lemma CrossNear.prev (h : CrossNear d x y) (hd : d.Native) (i j) :
    Coset.Close (F.depth (d i ((S.profile i).outIdx j))) ((x i).prev j) ((y i).prev j) := by
  cases j with
  | inl j => exact (h.lat i _).mono (F.depth_anti ((hd i).leg j))
  | inr j => exact Coset.Close.refl _ (Coset.mk _ 1)


lemma CrossNear.post (h : CrossNear d x y) (i j) :
    Coset.Close (F.depth (d i ((S.profile i).outIdx j))) ((x i).post j) ((y i).post j) := by
  cases j with
  | inl => exact h.lat i _
  | inr => exact h.aux i _

private lemma present_attests
    (a : R.I → Gauge R.n R.E F.osc.MF)
    (ha : ∀ i, Coset.mk F.osc.WB (a i) = Coset.toMer ((y i).lat (Fin.last _)))
    (t : (i : R.I) → (j : (S.profile i).Panel) →
      Gauge ((S.profile i).size j) ((S.profile i).Factors j) F.osc.MF)
    (ht : ∀ i j, ((S.profile i).step j).Renders (C'.tag ⟨i,j⟩) (t i j)
      ((y i).prev j) ((y i).post j)) :
    ∃ v, MerTune.Attests v y ∧ v.close = a ∧ ∀ i, (v i).tail = t i := by
  let f i := (y i).map (C'.toMer F.osc i)
  have hp i j : Coset.toMer ((y i).prev j) = (f i).prev j := by
    cases j
    · rfl
    · rw [Tags.String.prev,Coset.toMer_mk,map_one]
      rfl
  have hq i j : Coset.toMer ((y i).post j) = (f i).post j := by cases j <;> rfl
  choose v hv ea et using fun i => (f i).represent (a i) (ha i) (t i)
    (fun j => ⟨(ht i j).src.trans (hp i j),(ht i j).dst.trans (hq i j)⟩)
  exact ⟨v,fun i => (hv i).symm,funext ea,et⟩

include w

lemma Window.launch (hu : u.Soft r) (hx : u.Attests x) (hy : CrossNear d x y) :
    ∃ v, MerTune.Attests v y ∧ u.Concert v d (2*r) := by
  choose a ha ba using fun i => Coset.match_beat (hx.close i) (hy.lat i _)
  have room i j : 2*r < d i j := by linarith [w.room6 i j,w.p_sq,w.le_p,w.p_nonneg]
  choose t ht bt using fun i j => Step.render_beat ((x i).modifies j) ((y i).modifies j)
    (MerTune.renders hx ⟨i,j⟩) (hu.tail i j) w.nonneg (w.tag i j) (room i _)
    (hy.prev w.native i j) (hy.post i j)
  obtain ⟨v,hv,rfl,e⟩ := present_attests a ha t ht
  have htail i j : ((u i).tail j).Beat ((v i).tail j) (d i ((S.profile i).outIdx j) - 2*r) :=
    by rw [e]; exact bt i j
  have hpost i j : ((u i).post j).Beat ((v i).post j) (d i ((S.profile i).outIdx j) - 2*r) := by
    rw [Tags.Framed.post_eq_tail,Tags.Framed.post_eq_tail]
    exact (htail i j).mul (w.diag i j) (hu.tail i j) (by linarith [room i ((S.profile i).outIdx j)])
      (by linarith)
  refine ⟨v,hv,fun i => (ba i).mono (by linarith [w.nonneg]),fun i j => ?_,htail,hpost⟩
  cases j using Fin.cases with
  | zero =>
    rw [Tags.Framed.latFrame_zero,Tags.Framed.latFrame_zero]
    exact (beat_F C i (ba i) ((w.native i).pos _)).mono
      (by linarith [(w.native i).cut,w.nonneg])
  | succ j => exact hpost i (.inl j)

end Wall.Scene
end OAI.NumberTheory.Langlands.LatticeModifications
