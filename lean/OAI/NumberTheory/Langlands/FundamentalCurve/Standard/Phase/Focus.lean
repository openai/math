module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Splice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Chorus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook

/-!
# Family vectors of a single splice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ED ArithmeticIntersections bip Tower
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable [Division] {d : Type} [Fintype d] {A D : Diagram d L.H.B}

abbrev StageFamily (L : T.Level) := IsPencil (d := d) L.hScalar.target Set.univ

variable [L.Outlook] [PencilExtension.{0}]
open Level.Outlook

lemma splice_ok (a : L.hScalar.Horizontal A) (b : StageFamily L D) :
    L.hScalar.Horizontal (splice A D) where
  pencil := duo_pencil valid.effective a.pencil
    (PencilExtension.subst valid.effective b b.domain (by intros; trivial))
  pos := by
    rw [duo_rank valid]
    exact add_pos_of_pos_of_nonneg a.pos (brank_nonneg _)

omit [PencilExtension] in
lemma pad_ok (b : StageFamily L D) (Z) : StageFamily L (pad D Z) := by
  have c : L.hScalar.Family Set.univ D := ⟨valid, Upper.univ, b⟩
  exact (c.spect _).pencil

variable [Division.Laws] [B.R.Coherent]

abbrev snaps (L : T.Level) (A : Diagram d L.H.B) :=
  B.heightScalar.vec (L.realDiagram A)

lemma focus (a : L.hScalar.Horizontal A) (b : StageFamily L D) x :
    ∃ c : ℂ, c ≠ 0 ∧ snaps L (splice A D) x = c • snaps L A x := by
  have ds := realize (splice_ok a b)
  have u := realize a
  have h := ambient_valid (L := L)
  rcases (brank_nonneg (D 0)).eq_or_lt with z | p
  · refine ⟨1,one_ne_zero,?_⟩
    rw [one_smul]
    apply same_vec h ds u
    apply Diagram.IsoOn.post
    have y (W) : IsZeroA (mute D W) := by
      have c : L.hScalar.Family Set.univ D := ⟨valid, Upper.univ, b⟩
      apply L.H.faithful_gen.of_map_isZero
      exact L.H.rank_eq_zero.mp ((c.brank_apply _).trans z.symm)
    exact .mk (fun W _ => ⟨fst,inl,by
      apply ext_in
      · simp
      · exact ((y W).eq_to _).trans ((y W).eq_to _).symm, inl_fst .. ⟩)
      (fun _ _ _ _ f => map_fst ..)
  have r : L.hScalar.Horizontal D := ⟨b,p⟩
  have v := realize (r.subst valid (0 : Matrix d d GaussRat))
  change B.heightScalar.Horizontal (L.realDiagram (mute D)) at v
  have z : snaps L (mute D) x = 0 := by
    refine ((realize r).vec_subst h 0 x).trans ?_
    simp [rowAct_apply]
  let E := duetD (L.realDiagram A) (L.realDiagram (mute D))
  have e := duo_horiz h u v
  have w := duo_vec h u v x
  refine ⟨(brank (E 0) : ℂ)⁻¹ * brank (L.realDiagram A 0),
    mul_ne_zero (inv_ne_zero e.ne) u.ne, ?_⟩
  unfold snaps at *
  rw [z,smul_zero,add_zero] at w
  refine (same_post h _ A (mute D) ds e x).trans ?_
  rw [mul_smul,← w, inv_smul_smul₀ e.ne]

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
