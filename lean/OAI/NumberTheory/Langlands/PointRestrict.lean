module

public import OAI.NumberTheory.Langlands.MotionPoint
public import OAI.NumberTheory.Langlands.MotionArc.Arc
public import OAI.NumberTheory.Langlands.PlacesRestrict

/-! Restriction of point labels along arcs. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}

namespace MotionArc

omit [Stabilizers K] in
lemma gal_emb (a : MotionArc K ι ι') (x : F) :
    GalCompact.gal K a.k (ι'.emb ι'.finite (a.f.base x)) = ι.emb ι.finite x := by
  apply ι.bar.injective
  apply a.f.bar.injective
  rw [ClosureHom.bar_emb, ClosureHom.commutes]
  exact (congrArg (fun g : ClosureHom ℚ E =>
    g.bar (ι'.emb ι'.finite (a.f.base x))) a.eq).trans (ι'.bar_emb _ _)

end MotionArc

namespace PlacePt

lemma abv_emb (x : PlacePt K) (ι : ClosureHom ℚ F) (r : F) :
    x.abv (ι.emb ι.finite r) = (x.place ι).abv r :=
  (x.place_abv ι r _ (ι.bar_emb ..)).symm

lemma place_eq_of_abv_eq {x y : PlacePt K} (h : x.abv = y.abv) (ι : ClosureHom ℚ F) :
    x.place ι = y.place ι :=
  Place.ext (by intro; rw [← abv_emb, h, abv_emb])

lemma place_arc (x : PlacePt K) (a : MotionArc K ι ι') (t : Multiplicative ℝ) :
    ((t, a.k) • x).place ι = (x.place ι').restrict a.f.base := by
  apply Place.ext
  intro r
  rw [Place.abv_restrict, ← abv_emb, ← a.gal_emb, ← abv_emb]
  exact x.abv_smul (t, a.k) _

lemma place_restrict (x : PlacePt K) (f : ClosureHom F E) (h : f.comp ι = ι') :
    (x.place ι').restrict f.base = x.place ι := by
  have e : (1 : TimeGroup K) • x = x := one_smul _ _
  exact (x.place_arc (.incl K f h) 1).symm.trans (congrArg (fun y => y.place ι) e)

lemma restrict_rational (x : PlacePt K) (ι : ClosureHom ℚ F) :
    (x.place ι).restrict (algebraMap ℚ F) = x.rational := by
  rw [← Subsingleton.elim ι.base (algebraMap ℚ F)]
  exact x.place_restrict (ι := .id ℚ) ι rfl

lemma place_time_smul (x : PlacePt K) (ι : ClosureHom ℚ F) (t : Multiplicative ℝ) :
    ((t, (1 : K)) • x).place ι = x.place ι :=
  x.place_smul ι (t, 1)

end PlacePt

end OAI.NumberTheory.Langlands
