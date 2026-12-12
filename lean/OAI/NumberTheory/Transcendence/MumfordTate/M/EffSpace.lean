module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffLayers

/-!
# Geometric spaces in the expression representation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Deep MumfordTate Groups Matrix

/-- Geometric spaces on an index set, i.e. with chosen bases. -/
@[ext] structure GeoSpace (pp : PP) (K : IntermediateField ℚ ℂ) (n : Type)
    [DecidableEq n] [Fintype n] where
  val : Sys K n
  geo : GeometricAt pp K val

instance (pp : PP) (K : IntermediateField ℚ ℂ) [NumberField K] (n : Type)
    [DecidableEq n] [Fintype n] [ERep n] : ERep (GeoSpace pp K n) :=
  ⟨fun x => made (geoSeed pp) K x.val⟩

/-! ## Enumeration -/

namespace SysSearch

variable {pp : PP} {K : IntermediateField ℚ ℂ} {i : EFI}

/-- Fiber of an expression: all spaces differing from an evaluation
only in de Rham frame. -/
def completions (pp : PP) (e : GeoExpr K i) : Set (GeoSpace pp K i) :=
  {Y | ∃ X, e.Fits X ∧ X.IsHom Y.val 1}

section
variable {e : GeoExpr K i} (X : GeoSpace pp K i) (m : GL i K)

/-- Vary de Rham frame. -/
def vary (y : Sys K i) (d : GL i K) :=
  y.changeFrames 1 (GeneralLinearGroup.map (algebraMap K ℂ) d)

lemma vary_hom (y : Sys K i) (d : GL i K) : y.IsHom (vary y d) 1 :=
  RSys.isHom_changeFrames (b := 1) isRationalPoint_one
    (isRationalPoint_gl_iff_range.mpr ⟨d,rfl⟩)

def variant (hX : e.Fits X.val) (d : GL i K) : completions pp e :=
  ⟨⟨vary X.val d, (RSys.Pred.tensorClosed_generate _).epi X.geo
    (vary_hom X.val d) mbij_one.2⟩, X.val, hX, vary_hom X.val d⟩

lemma variant_surj (hX : e.Fits X.val) : Function.Surjective (variant X hX) := by
  rintro ⟨Y,y,hy,h⟩
  have m : X.val.IsHom Y.val 1 := by simpa using h.comp (e.unique hX hy)
  obtain ⟨g,r,hg⟩ := RSys.IsHom.exists_changeFrames (b := 1) m
  obtain ⟨d,rfl⟩ := isRationalPoint_gl_iff_range.mp r
  exact ⟨d,Subtype.ext (GeoSpace.ext hg.symm)⟩

end

lemma vary_made : Can (ALL (pp : PP) (K : IntermediateField ℚ ℂ) [NumberField K],
    nfData K ⟶ₑ INPUT (i : EFI) (X : GeoSpace pp K i) (d : GL i K),
      made (geoSeed pp) K (vary X.val d)) := by
  eff_intro pp K _ _ i (X,h) d
  eff_obtain e (he) := h
  eff_obtain fit := he eff_snd
  have v : GeoExpr.Epi X.val (vary X.val d) 1 := by
    simpa [GeoExpr.Epi] using And.intro (vary_hom X.val d) mbij_one.2
  eff_use (GeoExpr.quot (j := i) e 1)
  eff_split
  · rw [GeoExpr.input, GeoExpr.tag]
    eff
  · eff_split
    · rw [GeoExpr.frames]
      eff_use X.val
      eff_split
      · eff_split
        · eff
        eff_use d.val
        · eff
        simpa [vary] using (X.val.dR_changeFrames 1
          (GeneralLinearGroup.map (algebraMap K ℂ) d)).symm
      · exact ⟨fit,v⟩
    · exact ⟨X.val,fit,v⟩

variable (pp) (alg : GeometricAlgorithm pp)
include alg

lemma enum_fiber [GeneratorInput] : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
    nfData K ⟶ₑ INPUT i : EFI, ALL (e : GeoExpr K i) (_ : e.Valid),
      e.input (geoSeed pp) ⟶ₑ enumerate (completions pp e)) := by
  eff_intro K _ _ (i,hi) e he _
  eff_obtain X hX := alg.algorithm.completion K i e eff_snd he
  · eff
  · eff
  eff_have h : made (geoSeed pp) K X
  · eff_use e
    eff_split
    · eff
    eff_split
    · eff
    · exact hX
  let x : GeoSpace pp K i :=
    ⟨X,(alg.algorithm.coverage K i X hi.can).mp h.can⟩
  eff_have : getE x
  · eff_apply h
  eff_enum variant x hX
  · exact variant_surj x hX
  · eff_have := GeneratorInput.base K
    · eff
    eff
  · eff_intro d
    eff_change made (geoSeed pp) K (vary x.val d)
    eff_apply vary_made pp K i x d <;> eff

abbrev Candidates (pp : PP) (K : IntermediateField ℚ ℂ) (i : EFI) :=
  Σ (p : built pp K), Matrix p.val.i i ℚ

def term {pp} (p : Candidates pp K i) : GeoExpr K i :=
  p.1.val.e.sub p.2

omit alg in
lemma term_input : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
    INPUT (i : EFI) (p : Candidates pp K i), (term p).input (geoSeed pp)) := by
  eff_intro K _ i p
  unfold term
  rw [GeoExpr.input, GeoExpr.tag]
  eff

lemma enumerate_geoSpace [BettiBasisAPI] [GeneratorInput] [CellEnum] [FrameEnum] :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT i : EFI, enumerate (GeoSpace pp K i)) := by
  eff_intro K _ _ i
  eff_have : enumerate {p : Candidates pp K i // (term p).Valid}
  · eff_apply can_enum_subtype
    · eff
    eff_intro p
    eff_apply can_semi_of_decide
    eff_apply alg.algorithm.completion K i (term p) eff_fst
    · eff
    eff_apply (term_input pp) <;> eff
  eff_enum fun p : Σ x : {p : Candidates pp K i // (term p).Valid},
      completions pp (term x.val) => p.2.val
  · intro X
    obtain ⟨p,b,h⟩ := covered_fixed i X.val X.geo
    exact ⟨⟨⟨⟨p,b⟩,_,h⟩,X,_,h,X.val.isHom_id⟩,rfl⟩
  · eff_apply can_enum_sigma
    · eff
    eff_intro x
    eff_apply (enum_fiber pp alg) K i _ x.property
    · eff
    · eff
    eff_apply (term_input pp) <;> eff
  · eff

end SysSearch

end OAI.NumberTheory.Transcendence.Effective
