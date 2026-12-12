module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.FieldSpec
public import OAI.NumberTheory.Transcendence.Curves.Cobar.Frame

import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Empty
import OAI.NumberTheory.Transcendence.Groups.RSys.Period
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Local
import OAI.NumberTheory.Transcendence.MixedTate.MT.Pointed

/-!
# Comparison entries in the curve period field

By the word criterion and descent along quotients.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

namespace FieldProof

open Cell Groups MumfordTate

local notation "s" => algebraMap qbar ℂ

section

variable {X Y : Cell (SchFT qbar)} {i j d : ℤ}

/-- Every comparison matrix lies in the field. -/
def InField (X : Cell (SchFT qbar)) (i : ℤ) : Prop :=
  ∀ (I : Type) [DecidableEq I] [Fintype I] (r : X.Frames s i I),
    matrixField qbar r.period ≤ periodField

variable [Geo.Comparison]

local notation "R" => blankRule qbar

lemma of_pull {I : Type} [DecidableEq I] [Fintype I]
    (a : X.Frames s i I)
    (ha : matrixField qbar a.period ≤ periodField)
    (f : Y ⟶ X) (hf : Function.Surjective (pullB (Sp.pt s) ℂ i f)) :
    InField Y i := by
  intro J _ _ b
  have h : ((R).obj a).IsHom ((R).obj b) (pullMat s f a.b b.b) := by
    refine ⟨?_, ?_, fun t => t.elim⟩
    · exact isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩
    · rw [FrameRule.dR_pull]
      exact isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩
  exact (RSys.Subquotient.of_epi h
    (by rw [Frames.pull_eq_toMatrix, LinearMap.surjective_toMatrix_mulVec]; exact hf)
  ).matrixField_le.trans ha

lemma InField.pull (h : InField X i) (f : Y ⟶ X)
    (hf : Function.Surjective (pullB (Sp.pt s) ℂ i f)) : InField Y i :=
  of_pull (X.frames s i) (h _ _) f hf

lemma InField.iso (e : Y ≅ X) (h : InField X i) : InField Y i :=
  h.pull e.hom (pullBIso (Sp.pt s) ℂ i e).surjective

lemma InField.unshift (h : InField (X.shift d) i) (eq : d+j=i) : InField X j := by
  intro J _ _ b
  let a := (X.shift d).frames s i
  have h' : ((R).obj a).IsHom ((R).obj b) (shiftMat s eq a.b b.b) := by
    refine ⟨?_, ?_, fun t => t.elim⟩
    · exact isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩
    · rw [FrameRule.dR_shift]
      exact isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩
  exact (RSys.Subquotient.of_epi h' (by
    rw [Frames.shift_eq_toMatrix, LinearMap.surjective_toMatrix_mulVec]
    exact (shiftB _ _ _ eq).surjective)).matrixField_le.trans (h _ a)

/-! ## Reductions to raw paths -/

variable {U : SchFT qbar} {x y : 𝟙_ _ ⟶ U}

lemma path_from_raw {n : ℕ} (h : InField (Raw.cell x y n) 0) : InField (path x y n) 0 := by
  refine h.pull (toRaw x y n) (fun v => ⟨pullB _ _ _ (ofRaw x y n) v, ?_⟩)
  rw [pullB, pullB, ← pullS_comp_apply, pullS_apply,
    ← (raw_retract x y n).pull_H, ← pullS_apply, pullS_id]
  rfl

lemma one_from_raw (h : InField (Raw.cell x y 1) 0) : InField (single U) 1 := by
  have hb : InField (cone (Raw.attach x y 0)) 0 :=
    InField.iso (Raw.lastIso x y 0).symm h
  have hl : InField (Raw.layer U 1) 0 := by
    have := hb_base_subsingleton (Sp.pt s) ℂ one_ne_zero
    have := ((shiftB _ (Sp.pt s) ℂ (show (-1:ℤ)+1=0 by decide)).trans
      (pullBIso (Sp.pt s) ℂ 1 (Raw.baseIso x y).symm)).injective.subsingleton
    exact hb.pull (inCone _) (fun v => (exact_pullS_pullS _ _ (Raw.attach x y 0) 0 v).mp
      (Subsingleton.elim ..))
  exact InField.iso (singleIso (λ_ U).symm) (hl.unshift (j := 1) (by decide))

/-! ## The result on spectrum paths, by actual integration -/

variable [WordPeriods] [Perfect] [KunB] [CurveTopo] [CurveVanish]
  [IteratedComparison] [FreeCurve]

lemma aff_paths {A : Type} [CommRing A] [Algebra qbar A] [SmoothCurve qbar A]
    [ConnectedSpace (Sol s A)]
    (x y : Sol (.id (↥qbar)) A) (n : ℕ) :
    InField (Curve.raw x y n) 0 := by
  classical
  obtain ⟨α, _, ⟨b⟩⟩ := FreeCurve.exists_basis A s
  obtain ⟨ω, hω⟩ := b.exists_isFormBasis
  obtain ⟨d, h⟩ := WordPeriods.exists_integrates x y n ω
  obtain ⟨r, _, rP⟩ := h.compGL b hω
  apply of_pull r _ (Curve.projectRaw x y n)
  · exact (right_inv_forget (Curve.sec x) (Curve.sec y) n
      (Curve.profile_single b (x.extend s))
      (Curve.profile_pair b (x.extend s) x.affSec)).surjective
  · rw [← matrixField_glDual, rP, matrixField_le_iff]
    exact b.compGL_period hω n (fun a => (x a).property) (fun a => (y a).property)

lemma raw_paths [IsAffine U.X] (h : MixedTate.IsCurve U)
    (x y : 𝟙_ _ ⟶ U) (n : ℕ) :
    InField (Raw.cell x y n) 0 := by
  have := h.smooth
  have : PathConnectedSpace (U.pt (Sp.pt s)) := h.conn
  obtain ⟨A, _, _, _, ⟨e⟩⟩ := exists_aff_curve U h.dim
  let ec : U.pt (Sp.pt s) ≃ₜ Sol s A :=
    (TopCat.homeoOfIso ((SFT.anFunctor (Sp.pt s)).mapIso e)).trans
      (Sol.affPtHomeo s A).symm
  have := ec.surjective.pathConnectedSpace ec.continuous
  have surj : Function.Surjective (fun z : Sol (.id (↥qbar)) A => z.affSec) :=
    (SFT.sectionEquiv _).surjective.comp Sol.affPt_bijective.2
  obtain ⟨x', hx⟩ := surj (x ≫ e.hom)
  obtain ⟨y', hy⟩ := surj (y ≫ e.hom)
  have ha := aff_paths x' y' n
  unfold Curve.raw at ha
  dsimp only at hx hy
  rw [hx, hy] at ha
  exact InField.iso
    ((mapIdIso _).symm ≪≫ Raw.change n (𝟭 _) e.hom (by simp) (by simp))
    ha

lemma singleCurve [IsAffine U.X] (h : MixedTate.IsCurve U) :
    InField (single U) 1 := by
  obtain ⟨pt⟩ := h.conn.nonempty
  obtain ⟨x, _⟩ := SFT.exists_ratPt_mem (X := U) (Z := Set.univ)
    ⟨pt.val.support, trivial⟩ isOpen_univ.isLocallyClosed
  exact one_from_raw (raw_paths h (U.sectionEquiv x) (U.sectionEquiv x) 1)

end

public theorem assemblyStepField [WordPeriods] [Perfect] [KunB] [CurveTopo] [CurveVanish]
    [IteratedComparison] [FreeCurve] [Geo.Comparison] :
    CurveFrameField where
  one h _ _ _ r := matrixField_le_iff.mp (singleCurve h _ r)
  path h x y n _ _ _ r := matrixField_le_iff.mp (path_from_raw (raw_paths h x y n) _ r)

end FieldProof
end OAI.NumberTheory.Transcendence.Curves.Cobar
