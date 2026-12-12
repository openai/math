module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Projective maps by matrices

* `relMat` for matrix with left inverse; coordinates and action on points.
* `relEmb` for coordinate inclusions.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry
namespace Scheme.pt

universe u
variable {X Y : Scheme.{u}} {A : Type u} [CommRing A]

/-- Evaluation on global sections. -/
def evalTop (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom

@[simp]
lemma evalTop_pt (f : X ⟶ Y) (x : X.pt A) (a : Γ(Y, ⊤)) :
    (f.pt x).evalTop a = x.evalTop (f.appTop a) := rfl


lemma eval_global [IsLocalRing A] (x : X.pt A) (v : Γ(X, ⊤)) :
    x.eval (X.toSpecΓ.spCoord v) = x.evalTop v := by
  rw [show X.toSpecΓ.spCoord v = X.rawOf ⊤ v by
    funext y
    rw [Scheme.Hom.spCoord_toSpecΓ, X.rawOf_apply v trivial]]
  rw [eval_rawOf_appLE x ⊤ le_rfl, Scheme.Hom.appLE_top]
  rfl

end Scheme.pt

namespace PSpace

variable {ι κ υ : Type} {S T : Scheme.{0}}

open scoped Matrix

/-- Split monomorphism matrix. -/
def MatInj {R : Type*} [Semiring R] [Fintype κ] (A : Matrix κ ι R) : Prop :=
  ∃ B : Matrix ι κ R, ∀ [DecidableEq ι], B * A = 1

namespace MatInj

section

variable {R R' : Type*} [Semiring R] [Semiring R']

theorem of_left [Fintype κ] [DecidableEq ι] {A : Matrix κ ι R}
    (B : Matrix ι κ R) (h : B * A = 1) : MatInj A := by
  rename_i dec
  exact ⟨B, fun {dec'} => by obtain rfl : dec = dec' := Subsingleton.elim ..; exact h⟩

lemma one [Fintype ι] [DecidableEq ι] : MatInj (1 : Matrix ι ι R) :=
  .of_left 1 (Matrix.one_mul _)

lemma mul [Fintype κ] [Fintype υ] {A : Matrix κ ι R} {B : Matrix υ κ R}
    (hB : MatInj B) (hA : MatInj A) : MatInj (B * A) := by
  classical
  obtain ⟨B', h⟩ := hB
  obtain ⟨A', g⟩ := hA
  refine of_left (A' * B') ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B', h, Matrix.one_mul, g]

lemma map [Fintype κ] {A : Matrix κ ι R} (hA : MatInj A)
    (f : R →+* R') : MatInj (A.map f) := by
  classical
  obtain ⟨B, h⟩ := hA
  refine of_left (B.map f) ?_
  rw [← Matrix.map_mul, h, Matrix.map_one f (map_zero _) (map_one _)]

end

variable [Fintype ι] [Fintype κ] {A : Matrix κ ι Γ(T, ⊤)}

lemma generates (h : MatInj A) {L : T.Line} {s : ι → T.Raw} (hs : L.Generates s) :
    L.Generates (A.map T.toSpecΓ.spCoord *ᵥ s) where
  reg i := by
    apply LineBundle.reg_sum
    exact fun j _ => (hs.reg j).left_mul (fun x => (T.toSpecΓ.regAt_spCoord (A i j) x).to𝒪)
  exists_isUnit x := by
    classical
    obtain ⟨i, hi⟩ := hs.exists_isUnit x
    by_contra! hall
    obtain ⟨B, e⟩ := h.map T.toSpecΓ.spCoord
    have : s i x ∈ IsLocalRing.maximalIdeal _ := by
      have q : B *ᵥ (A.map T.toSpecΓ.spCoord *ᵥ s) = s := by
        rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
      rw [← q, Matrix.mulVec, dotProduct, Finset.sum_apply]
      apply Ideal.sum_mem
      exact fun j _ => Ideal.mul_mem_left _ _ (hall j)
    exact this hi

end MatInj

section relMat

variable [Fintype ι] [Fintype κ]

/-- Relative matrix morphism. -/
def relMat (A : Matrix κ ι Γ(S, ⊤)) (h : MatInj A) : rel ι S ⟶ rel κ S :=
  relLift _ <| ((h.map (rel ι S).π.appTop.hom).generates (generates_pull_X (relSnd ι S))).hom

lemma hasCoords_relMat (A : Matrix κ ι Γ(S, ⊤)) (h : MatInj A) :
    HasCoords ((relMat A h).hom ≫ relSnd κ S)
      (((A.map (rel ι S).π.appTop.hom).map (rel ι S).X.toSpecΓ.spCoord) *ᵥ (relX S)) := by
  rw [relMat, relLift_snd]
  apply LineBundle.Generates.hasCoords

end relMat

section embMat

open Classical in
/-- Matrix of coordinate inclusion; the corresponding submatrix of the identity. -/
def embMat (R : Type*) [Semiring R] (e : ι ↪ κ) : Matrix κ ι R :=
  (1 : Matrix κ κ R).submatrix id e

variable {R R' : Type*} [Semiring R] [Semiring R']

lemma embMat_apply [DecidableEq κ] (e : ι ↪ κ) (j : κ) (i : ι) :
    embMat R e j i = if j = e i then 1 else 0 := by
  simp [embMat, Matrix.one_apply]

lemma embMat_eq [DecidableEq κ] (e : ι ↪ κ) :
    embMat R e = (1 : Matrix κ κ R).submatrix id e := by
  ext; simp [embMat_apply, Matrix.one_apply]

lemma mul_embMat [Fintype κ] (M : Matrix υ κ R) (e : ι ↪ κ) :
    M * embMat R e = M.submatrix id e := by
  classical
  ext; simp [Matrix.mul_apply, embMat_apply]

lemma embMat_refl [DecidableEq ι] :
    embMat R (.refl ι) = (1 : Matrix ι ι R) := by
  ext; simp [embMat_apply, Matrix.one_apply]

lemma embMat_trans [Fintype κ] (e : ι ↪ κ) (g : κ ↪ υ) :
    embMat R (e.trans g) = embMat R g * embMat R e := by
  rw [mul_embMat]
  rfl

lemma map_embMat (f : R →+* R') (e : ι ↪ κ) :
    (embMat R e).map f = embMat R' e := by
  classical
  ext; simp [embMat_apply]

lemma embMat_inj [Fintype κ] (e : ι ↪ κ) :
    MatInj (embMat R e) := by
  classical
  apply MatInj.of_left (embMat R e)ᵀ
  rw [mul_embMat]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, embMat_apply,
    e.injective.eq_iff, Matrix.one_apply]
  rw [eq_comm (a := i)]

lemma embMat_mulVec_at [Fintype ι] (e : ι ↪ κ) (v : ι → R) (i : ι) :
    (embMat R e *ᵥ v) (e i) = v i := by
  classical
  simp [Matrix.mulVec, dotProduct, embMat_apply]

lemma embMat_mulVec_out [Fintype ι] (e : ι ↪ κ) (v : ι → R) {j : κ}
    (hj : j ∉ Set.range e) : (embMat R e *ᵥ v) j = 0 := by
  classical
  have h (i : ι) : j ≠ e i := fun h => hj ⟨i, h.symm⟩
  simp [Matrix.mulVec, dotProduct, embMat_apply, h]

end embMat

variable {R : Type} [CommRing R] {s : S.pt R}

section functor

variable [Fintype ι] [Fintype κ]

set_option maxHeartbeats 800000 in
lemma Rep.relMat [IsLocalRing R] (A : Matrix κ ι Γ(S, ⊤)) (h : MatInj A)
    {x : (rel ι S).pt s} {v : ι → R} (hv : Rep (relPt x) v) :
    Rep (relPt ((relMat A h).pt x)) (A.map s.evalTop *ᵥ v) := by
  obtain ⟨u, rfl⟩ := ((hasCoords_relX S).rep x.val).exists_unit_smul hv
  rw [Matrix.mulVec_smul]
  refine Rep.unit_smul ?_ u
  change Rep (((PSpace.relMat A h).hom ≫ relSnd κ S).pt x.val) _
  have he : (A.map s.evalTop *ᵥ (fun j => x.val.eval (relX S j))) =
      (fun j => x.val.eval
        ((((A.map (rel ι S).π.appTop.hom).map (rel ι S).X.toSpecΓ.spCoord) *ᵥ relX S) j)) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hEval := (congrArg (fun t : S.pt R => t.evalTop (A j i)) x.property.symm).trans
      ((Scheme.pt.evalTop_pt (rel ι S).π x.val (A j i)).trans
        (x.val.eval_global ((rel ι S).π.appTop (A j i))).symm)
    exact (congrArg (· * x.val.eval (relX S i)) hEval).trans (map_mul x.val.eval _ _).symm
  exact he.symm ▸ (hasCoords_relMat A h).rep x.val

lemma relMat_one [DecidableEq ι] :
    relMat (1 : Matrix ι ι Γ(S, ⊤)) MatInj.one = 𝟙 _ := by
  apply SFT.Hom.ext_local_pt
  intro R _ _ s x
  obtain ⟨v, hv⟩ := exists_rep (relPt x)
  rw [SFT.pt_id]
  apply relPt_injective
  refine (hv.relMat _ MatInj.one).unique ?_
  rwa [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

lemma relMat_mul [Fintype υ] (A : Matrix κ ι Γ(S, ⊤)) (hA : MatInj A)
    (B : Matrix υ κ Γ(S, ⊤)) (hB : MatInj B) :
    relMat (B * A) (hB.mul hA) = relMat A hA ≫ relMat B hB := by
  apply SFT.Hom.ext_local_pt
  intro R _ _ s x
  obtain ⟨v, hv⟩ := exists_rep (relPt x)
  rw [SFT.pt_comp]
  apply relPt_injective
  refine (hv.relMat _ (hB.mul hA)).unique ?_
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]
  exact ((hv.relMat _ hA).relMat _ hB)

lemma relCart_comm_relMat (g : S ⟶ T) (A : Matrix κ ι Γ(T, ⊤)) (h : MatInj A) :
    (relCart ι g).Comm (relCart κ g)
      (relMat (A.map g.appTop.hom) (h.map _)) (relMat A h) := by
  rw [relCart_comm_iff]
  apply Scheme.Hom.ext_local_pt
  intro R _ _ z
  let x : (rel ι S).pt ((rel ι S).π.pt z) := ⟨z, rfl⟩
  let y := (relCart ι g).pt x
  obtain ⟨v, hv⟩ := exists_rep (relPt x)
  have hy : Rep (relPt y) v := by simpa [y]
  simp only [Scheme.pt.pt_comp]
  exact (hv.relMat _ (h.map g.appTop.hom)).unique (hy.relMat _ h)

lemma relMat_pt_range [IsLocalRing R] (A : Matrix κ ι Γ(S, ⊤)) (h : MatInj A)
    {y : (rel κ S).pt s} {w : κ → R} (hw : Rep (relPt y) w) :
    y ∈ Set.range (relMat A h).pt ↔ w ∈ Set.range ((A.map s.evalTop).mulVec) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := exists_rep (relPt x)
    obtain ⟨u, rfl⟩ := (hv.relMat A h).exists_unit_smul hw
    exact ⟨u • v, Matrix.mulVec_smul ..⟩
  · rintro ⟨v, rfl⟩
    have vu : Unimod v := by
      refine top_unique ?_
      rw [← hw.unimod]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      apply Ideal.sum_mem
      exact fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    let x := relPtLift s (ofVec v vu)
    have hx : Rep (relPt x) v := by simpa [x] using rep_ofVec v vu
    exact ⟨x, relPt_injective ((hx.relMat A h).unique hw)⟩

lemma isClosedImmersion_relMat (A : Matrix κ ι Γ(S, ⊤)) (h : MatInj A) :
    IsClosedImmersion (relMat A h).hom := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  constructor
  · rw [← IsProper.comp_iff (g := (rel κ S).π), SFT.Hom.over]
    infer_instance
  · apply Scheme.Hom.mono_of_localPt
    intro R _ _
    apply SFT.Hom.injective_pt_of_fiberwise
    intro s x y e
    obtain ⟨v, hv⟩ := exists_rep (relPt x)
    obtain ⟨w, hw⟩ := exists_rep (relPt y)
    obtain ⟨u, hu⟩ := ((hv.relMat A h).eq_iff (hw.relMat A h)).mp (by rw [e])
    apply relPt_injective
    refine (hv.eq_iff hw).mpr ⟨u, ?_⟩
    classical
    obtain ⟨B, hB⟩ := h.map s.evalTop
    rw [← Matrix.mulVec_smul] at hu
    have t := congrArg B.mulVec hu
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB, Matrix.one_mulVec,
      Matrix.one_mulVec] at t

end functor

section Emb

/-- Coordinate embedding on relative projective space. -/
def relEmb [Finite ι] [Finite κ] (S : Scheme.{0}) (e : ι ↪ κ) : rel ι S ⟶ rel κ S :=
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  relMat (embMat _ e) (embMat_inj _)

lemma relEmb_eq [f : Fintype ι] [g : Fintype κ] (S : Scheme.{0}) (e : ι ↪ κ) :
    relEmb S e = relMat (embMat _ e) (embMat_inj _) := by
  suffices ∀ [Finite ι] [Finite κ] [Fintype ι] [Fintype κ],
      relEmb S e = relMat (embMat _ e) (embMat_inj _) from this
  intro fi fk
  let i := @Fintype.ofFinite ι fi
  let k := @Fintype.ofFinite κ fk
  intro f g
  obtain rfl : f = i := Subsingleton.elim ..
  obtain rfl : g = k := Subsingleton.elim ..
  rfl

lemma Rep.relEmb [Fintype ι] [Finite κ] [IsLocalRing R] (e : ι ↪ κ)
    {x : (rel ι S).pt s} {v : ι → R} (hv : Rep (relPt x) v) :
    Rep (relPt ((relEmb S e).pt x)) (embMat R e *ᵥ v) := by
  let := Fintype.ofFinite κ
  rw [relEmb_eq, ← map_embMat s.evalTop]
  exact hv.relMat _ (embMat_inj _)

variable [Finite ι] [Finite κ]

lemma isClosedImmersion_relEmb (S : Scheme.{0}) (e : ι ↪ κ) :
    IsClosedImmersion (relEmb S e).hom := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [relEmb_eq]
  exact isClosedImmersion_relMat _ _

lemma relEmb_pt_range [IsLocalRing R] (e : ι ↪ κ) {y : (rel κ S).pt s} {w : κ → R}
    (hw : Rep (relPt y) w) :
    y ∈ Set.range (relEmb S e).pt ↔ ∀ j ∉ Set.range e, w j = 0 := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [relEmb_eq, relMat_pt_range _ _ hw, map_embMat]
  constructor
  · rintro ⟨v, rfl⟩ j hj
    exact embMat_mulVec_out _ _ hj
  · intro h
    refine ⟨w ∘ e, funext fun j => ?_⟩
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      exact embMat_mulVec_at _ _ _
    · rw [embMat_mulVec_out _ _ hj, h _ hj]

@[simp] lemma relEmb_refl (S : Scheme.{0}) :
    relEmb S (.refl ι) = 𝟙 _ := by
  let := Fintype.ofFinite ι
  classical
  rw [relEmb_eq, ← @relMat_one ι]
  congr 1

lemma relEmb_trans [Finite υ] (S : Scheme.{0}) (e : ι ↪ κ) (g : κ ↪ υ) :
    relEmb S (e.trans g) = relEmb S e ≫ relEmb S g := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite υ
  rw [relEmb_eq, relEmb_eq, relEmb_eq, ← relMat_mul]
  congr 1
  exact embMat_trans ..

lemma relCart_comm_relEmb (f : S ⟶ T) (e : ι ↪ κ) :
    (relCart ι f).Comm (relCart κ f) (relEmb S e) (relEmb T e) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [relEmb_eq, relEmb_eq]
  convert relCart_comm_relMat f _ (embMat_inj e) using 2
  exact (map_embMat ..).symm

/-- Coordinate permutation. -/
def relPerm (S : Scheme.{0}) (e : ι ≃ κ) : rel ι S ≅ rel κ S where
  hom := relEmb S e.toEmbedding
  inv := relEmb S e.symm.toEmbedding
  hom_inv_id := by
    rw [← relEmb_trans, ← relEmb_refl]; congr 1; ext; simp
  inv_hom_id := by
    rw [← relEmb_trans, ← relEmb_refl]; congr 1; ext; simp

lemma Rep.relPerm [IsLocalRing R] (e : ι ≃ κ)
    {x : (rel ι S).pt s} {v : ι → R} (hv : Rep (relPt x) v) :
    Rep (relPt ((relPerm S e).hom.pt x)) (v ∘ e.symm) := by
  let := Fintype.ofFinite ι
  change Rep (relPt ((PSpace.relEmb S e.toEmbedding).pt x)) _
  convert hv.relEmb e.toEmbedding using 1
  apply funext
  rintro j
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact (embMat_mulVec_at ..).symm

end Emb

end PSpace
end AlgebraicGeometry
