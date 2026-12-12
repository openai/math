module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Roof
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BettiSpec
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.WeakPull
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GeomAPI
public import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareMaps
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareForms

/-!
# Assembly: effective de Rham, semidecision

Represent classes by roofs (smooth affine resolution + global forms
cocycle). On smooth affines, all operations are directly available by
working on global forms; equality is semidecidable.

Given a class and a map from another smooth affine cell X, we can
compute the pullback in global forms over X. Seek a smooth affine
cell mapping to both X and the resolution, such that

* the square commutes on cohomology in the given degree,
* pullback from X is injective,
* after this pullback the candidate agrees with the pullback of
  the given cocycle.

All these tests are semidecidable. Existence uses weak pullbacks.
This lets us change representations at will and transport
all the operations.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

open Cell Function Refine

namespace SemiProof

variable [Comparison] [SmoothAffineResolution] [CellAPI]

section geometry

variable {K : Type} [Field K] {X B : Cell (SchFT K)} {i : ℤ}

def Resolves {A : Cell (SchFT K)} (f : A ⟶ X) (i : ℤ) : Prop :=
  (∀ j, Smooth (A.X j).π) ∧
    (∀ j, IsAffine (A.X j).X) ∧ Bijective (pullD i f)

lemma resolves (s : K →+* ℂ) (X : Cell (SchFT K)) (i : ℤ) :
    ∃ (A : SCell K) (f : A.obj ⟶ X), Resolves f i := by
  have : CharZero K := s.charZero
  obtain ⟨A, f, ha, hs, hb⟩ := SmoothAffineResolution.resolve X i
  obtain ⟨A, rfl⟩ := SCell.surj A
  exact ⟨A,f,hs,ha,(pullD_bijective_iff s i f).mpr (hb _ ℚ _ le_rfl)⟩

lemma pullD_eq_forms (s : K →+* ℂ) (r : DRRoof X i) (g : B ⟶ X)
    (y : (B.coh (NΓ K)).H i) :
    pullD i g r.val = B.fromForms i y ↔
      ∃ (R : SCell K) (a : R.obj ⟶ r.A.obj) (b : R.obj ⟶ B),
        (∀ j, Smooth (R.obj.X j).π) ∧ (∀ j, IsAffine (R.obj.X j).X) ∧
        Injective (pullD i b) ∧ pullD i (a ≫ r.f) = pullD i (b ≫ g) ∧
        (pull (NΓ K) a).H i r.cls = (pull (NΓ K) b).H i y := by
  have iff (R : Cell (SchFT K)) (a : R ⟶ r.A.obj) (b : R ⟶ B)
      (hs : ∀ j, Smooth (R.X j).π) (ha : ∀ j, IsAffine (R.X j).X)
      (ib : Injective (pullD i b)) (e : pullD i (a ≫ r.f) = pullD i (b ≫ g)) :
      pullD i g r.val = B.fromForms i y ↔
        (pull (NΓ K) a).H i r.cls = (pull (NΓ K) b).H i y := by
    rw [← ib.eq_iff, ← LinearMap.comp_apply, ← pullD_comp, ← e, pullD_comp,
      LinearMap.comp_apply, r.pullD_val, pullD_fromForms, pullD_fromForms,
      (R.fromForms_bijective s hs ha i).1.eq_iff]

  constructor
  · intro h
    obtain ⟨R, a, b, ib, e⟩ := exists_cover_pull (dR K) i r.f g r.bijective.1
    have ee : pullD i (a ≫ r.f) = pullD i (b ≫ g) :=
      LinearMap.ext (by
        have := DFunLike.congr_fun e
        exact this)
    obtain ⟨S,k,hs,ha,bij⟩ := resolves s R i
    have e' : pullD i ((k ≫ a) ≫ r.f) = pullD i ((k ≫ b) ≫ g) := by
      rw [Category.assoc, pullD_comp, ee, ← pullD_comp, Category.assoc]
    have ib' : Injective (pullD i (k ≫ b)) := by
      rw [pullD_comp]
      exact bij.1.comp ib
    exact ⟨S,k ≫ a,k ≫ b,hs,ha,ib',e',(iff _ _ _ hs ha ib' e').mp h⟩
  · rintro ⟨R,a,b,hs,ha,ib,e,h⟩
    exact (iff _ a b hs ha ib e).mpr h

def chart (s : K →+* ℂ) (f : B ⟶ X) (h : Resolves f i) :
    X.HD i ≃ₗ[K] (B.coh (NΓ K)).H i :=
  (LinearEquiv.ofBijective _ h.2.2).trans
    (LinearEquiv.ofBijective _ (B.fromForms_bijective s h.1 h.2.1 i)).symm

omit [SmoothAffineResolution] [CellAPI] in
lemma chart_eq (s : K →+* ℂ) (f : B ⟶ X) (h : Resolves f i) (x y) :
    pullD i f x = B.fromForms i y ↔ y = chart s f h x :=
  Eq.comm.trans (LinearEquiv.ofBijective _ (B.fromForms_bijective s h.1 h.2.1 i)).eq_symm_apply.symm

end geometry

attribute [local effect] EDRTests.test

variable [GeomAPI] [AffineAPI] [EDRTests] [EDRForms]

lemma semiForms :
    Can (EDRFIELD K, ECELL K X B, INPUT (g : B ⟶ X) (i : ℤ) (x : X.HD i),
      INPUT y, semi (pullD i g x = B.fromForms i y)) := by
  eff_intro' K +_ +e X B g i (x,h) y
  eff_obtain s := e
  eff_obtain r hr := h
  rw [← hr, pullD_eq_forms s]
  eff

@[local effect] lemma canChart :
    Can (EDRFIELD K, ALL s, ECELL K X, INPUT (B : SCell K) (f : B.obj ⟶ X) (i : ℤ),
      ALL h : Resolves f i, getE (chart s f h)) := by
  eff_intro' K s X B f i h
  have := h.2.1
  eff_split
  · eff_intro x
    eff_search_eq fun y => pullD i f x = B.obj.fromForms i y
    · exact chart_eq s f h x
    · eff
    · eff [semiForms]
  · eff_intro y
    eff_apply writeHD K X i B f h.1 h.2.1 h.2.2 _ y
    · rw [chart_eq s f h]
      exact ((chart s f h).apply_symm_apply y).symm
    all_goals eff

omit [Comparison] [SmoothAffineResolution] [CellAPI]
  [GeomAPI] [AffineAPI] [EDRTests] [EDRForms] in
lemma transport :
    Can (ALL (K M N : Type*) [Ring K] [AddCommGroup M] [AddCommGroup N]
        [Module K M] [Module K N] [ERep K] [ERep M] [ERep N],
      INPUT _e : M ≃ₗ[K] N, moduleOps K N ⟶ₑ enumerate N ⟶ₑ semiEqE N ⟶ₑ
        (moduleOps K M ∧ₑ enumerate M ∧ₑ semiEqE M)) := by

  eff_intro' K M N e +_ +_ +_
  eff_split
  · eff_split
    · eff_split
      · eff_split
        · rw [← e.symm.map_zero]
          eff
        · eff_intro x y
          eff_via e.symm (e x + e y)
          · eff
          · simp
      · eff_intro x
        eff_via e.symm (-e x)
        · eff
        · simp
    · eff_intro r x
      eff_via e.symm (r • e x)
      · eff
      · simp
  · eff_split
    · eff_apply can_enum_surj _ _ e.symm e.symm.surjective
      all_goals eff
    · eff_intro x y
      rw [← e.injective.eq_iff]
      eff

@[local effect] lemma canData :
    Can (EDRFIELD K, ECELL K X, INPUT i,
      moduleOps K (X.HD i) ∧ₑ enumerate (X.HD i) ∧ₑ semiEqE (X.HD i)) := by
  eff_intro' K +_ +e X i
  eff_obtain s := e
  eff_obtain w h : FIND w : Σ A : SCell K, A.obj ⟶ X, Resolves w.2 i
  · eff_search
    · exact Sigma.exists.mpr (resolves s X i)
    · eff
    · unfold Resolves
      eff
  have := h.2.1
  eff_apply transport _ _ _ (chart s w.2 h)
  all_goals eff

lemma canFromForms :
    Can (EDRFIELD K, ECELL K X, INPUT i, getE (X.fromForms i)) := by
  eff_intro' K X i y
  eff_search_eq fun x => pullD i (𝟙 X) x = X.fromForms i y
  · simp [pullD_id]
  · eff
  · eff [semiForms]

lemma canPull :
    Can (EDRFIELD K, ECELL K X Y, INPUT (f : X ⟶ Y) (i : ℤ), getE (pullD i f)) := by
  eff_intro' K X Y f i x
  eff_search_eq fun y => pullD i f x = y
  · exact fun _ => eq_comm
  · eff
  eff_intro (y,hy)
  eff_obtain r hr := hy
  dsimp only
  rw [← hr, ← r.bijective.1.eq_iff, r.pullD_val,
    ← LinearMap.comp_apply, ← pullD_comp]
  eff [semiForms]

lemma canShift :
    Can (EDRFIELD K, ECELL K X, INPUT s j i : ℤ, ALL h : s+j=i, getE (X.shiftD h)) := by
  eff_intro' K X s j i h
  eff_apply Vector.linearEquiv_of_coe
  · eff
  · eff
  eff_intro x
  eff_search_eq fun y => X.shiftD h x = y
  · exact fun _ => eq_comm
  · eff
  eff_intro (y,hy)
  eff_obtain r hr := hy
  dsimp only
  let z := (r.A.obj.HShift (NΓ K) h).symm r.cls
  eff_semi_via pullD i (shiftMap r.f s) x = (r.A.obj.shift s).fromForms i z
  · unfold z
    eff [semiForms]
  · rw [← hr, ← r.bijective.1.eq_iff, ← (r.A.obj.shiftD h).injective.eq_iff,
      shiftD_pullD, shiftD_fromForms, r.pullD_val]
    unfold z
    rw [AddEquiv.apply_symm_apply]

end SemiProof

public theorem EDRSemi.assemblyStep [Comparison] [SmoothAffineResolution]
    [CellAPI] [GeomAPI] [AffineAPI] [EDRTests] [EDRForms] : EDRSemi where
  data := SemiProof.canData
  fromForms := SemiProof.canFromForms
  pullD := SemiProof.canPull
  shift := SemiProof.canShift

end OAI.NumberTheory.Transcendence.Effective
