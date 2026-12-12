module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecRead
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecSemantics
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-!
# Expression coverage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open Matrix MumfordTate Groups

variable (pp : Deep.PP) (K : IntermediateField ℚ ℂ)

def expressible : RSys.Pred K (RI K) := fun {n} _ _ X =>
  ∃ (l : Label n) (e : Expr K (.of l)), e.Fits pp X

lemma exists_expr_of_mono {i : Idx} {X : Sys K i}
    {n : Type} [DecidableEq n] [Fintype n] {Y : Sys K n}
    (hy : expressible pp K Y)
    {b : Matrix n i ℂ} (hb : X.IsHom Y b) (hinj : Function.Injective b.mulVec) :
    ∃ e : Expr K i, e.Fits pp X := by
  obtain ⟨l,e,h⟩ := hy
  obtain ⟨b,rfl⟩ := isRationalPoint_matrix_iff_range.mp hb.rat
  exact ⟨.sub e b, Y, h, hb, hinj⟩

lemma expressible_closed : (expressible pp K).TensorClosed := by
  apply RSys.Pred.TensorClosed.of_mono
  · exact ⟨.unit, .unit, by rw [Expr.Fits]⟩
  · rintro _ _ _ _ _ _ _ _ ⟨_,e,h⟩ ⟨_,f,k⟩
    exact ⟨_, e.sum f, _,_,h,k,rfl⟩
  · rintro _ _ _ _ _ _ _ _ ⟨_,e,h⟩ ⟨_,f,k⟩
    exact ⟨_, e.tens f, _,_,h,k,rfl⟩
  · rintro _ _ _ _ ⟨_,e,h⟩
    exact ⟨_, e.dual, _,h,rfl⟩
  · intro n _ _ _ _ _ _ _ _ hy hb hinj
    obtain ⟨l⟩ := Label.exists_label n
    exact ⟨l, exists_expr_of_mono pp K hy hb hinj⟩

lemma geometric_expressible (gm : Geometry) :
    GeometricAt pp K ≤ expressible pp K := by
  apply RSys.Pred.generate_le _ (expressible_closed pp K)
  rintro n _ _ _ ⟨A,d,r,rfl⟩
  obtain ⟨⟨m⟩,⟨frames⟩⟩ := gm.rat.exists_display A
  obtain ⟨l⟩ := Label.exists_label n
  exact ⟨l, .rat {cell := A, label := m, degree := d} r, by rw [Expr.Fits]⟩

variable [GeneratorInput]

lemma fits_sound (gm : Geometry) (g : GeometricAlgorithm pp)
    (x : Problem) (X : Sys x.K x.i) :
    ((x.expr.frames pp X).Admits ↔ x.expr.Fits pp X) ∧
      (x.expr.Fits pp X → Geometric pp x.K X) := by
  have h : Can x.input.task := (admits_iff _).mp (x.admits gm)
  have hp : Can (x.expr.parsed pp) := by
    eff_apply (Problem.parse pp) x eff_snd
    eff
  obtain ⟨r,hp⟩ := can_eSome_iff.mp hp
  obtain ⟨t,hp⟩ := can_eSome_iff.mp hp
  obtain ⟨ht,hp⟩ := can_ensureE_iff.mp hp
  rw [ht X]
  constructor
  · rw [← g.algorithm.frames t X hp.right.right.left]
    apply admits_iff_of_codec
    eff_apply hp eff_snd eff_snd eff_snd X
  · intro hf
    apply (g.algorithm.coverage x.K x.i X hp.right.left).mp
    exact can_eSome_iff.mpr ⟨t, can_eBoth_iff.mpr ⟨hp.right.right.left,
      can_ensureE_iff.mpr ⟨hf, (g.algorithm.frames t X hp.right.right.left).mpr hf⟩⟩⟩

lemma coverage [NumberField K] (gm : Geometry) (g : GeometricAlgorithm pp)
    (i : Idx) (X : Sys K i) :
    (∃ e : Expr K i, e.Fits pp X) ↔ Geometric pp K X := by
  constructor
  · rintro ⟨e,h⟩
    exact (fits_sound pp gm g {K, i, expr := e} X).2 h
  · intro h
    exact exists_expr_of_mono pp K (geometric_expressible pp K gm _ _ _ _ h)
      X.isHom_id mbij_one.1

end OAI.NumberTheory.Transcendence.Effective.Codec
