module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Transport
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale

/-!
# Lens naturality
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Matrix AlgebraicGeometry Cell Arith.Local CategoryTheory Function

variable {K L : Type} [Field K] [Field L] {s : K →+* ℂ} {t : L →+* ℂ}

def forget (h : GalAt t ≤ GalAt s) : LI t → LI s
  | .hod w => .hod w
  | .et p g => .et p (Subgroup.inclusion h g)

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

noncomputable abbrev changeField (X : Lens s n) (h : GalAt t ≤ GalAt s) : Lens t n :=
  X.restrict ⊤ (forget h)

lemma changeField_self (X : Lens s n) : changeField X le_rfl = X := by
  have e : forget (le_refl (GalAt s)) = id := funext fun i => by cases i <;> rfl
  rw [changeField, e]; rfl

variable {A : Cell (SchFT K)} {B : Cell (SchFT L)} {i : ℤ}
variable (a : A.Frames s i n) (b : B.Frames t i m)


lemma lens_hasMHS [FrameMixed] : a.lens.HasMHS LI.hod a.mhs :=
  ⟨fun _ => rfl, fun _ => definedOver_top _⟩

variable [ArchTheory] [ArtinKit]

lemma lens_along (h : GalAt t ≤ GalAt s)
    {u : K →+* L} (f : B.Along A (Sp.map u)) (e : t.comp u = s) :
    (changeField a.lens h).IsHom b.lens (f.pullMat e a.b b.b) := by
  have ar := (archRule_natural ⊤).along .top f e a b
  refine ⟨ar.rat, isRationalPoint_top _, ?_⟩
  rintro (x|⟨p, σ⟩)
  · exact ar.comm _
  · let τ := Subgroup.inclusion h σ
    have d : (Sp.map u).pt (Sp.pt t) = Sp.pt s := Geo.hol_pt_comp e
    -- As for etTrans_pull
    let g := B.bc (Sp.map t)
    have hs := galAt_place σ⁻¹
    have ht := galAt_place (s := t) 1
    have hf := (g.comp' f _ rfl).expresses_etAt a p τ
       (Along.pt_comp' hs d rfl) (Along.pt_comp' ht d rfl) (fun _ => σ.val.apply_symm_apply _)
    simp_rw [Along.etLift_comp' g f rfl p i hs d, Along.etLift_comp' g f rfl p i ht d] at hf
    have eq := hf.square (b.expresses_etAt p σ)
      ((Expresses.toMatrix a.b b.b _).mapₛₗ _)
      ((Expresses.toMatrix a.b b.b _).mapₛₗ _)
      ((B.isCart_bc _).etBasis b p ht).linearIndependent

    have eq' := congrArg (·.map (stdEmb p)) eq.symm
    rw [Matrix.map_mul, Matrix.map_mul, RSys.map_map_rat] at eq'
    exact eq'

lemma lens_sq_along (h : GalAt t ≤ GalAt s)
    {u : K →+* L} (f : B.Along A (Sp.map u)) (e : t.comp u = s)
    (hu : Surjective (f.pullB ℚ i (Geo.hol_pt_comp e))) :
    b.lens.Subquotient (changeField a.lens h) :=
  .of_epi (lens_along a b h f e) ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr hu)

variable {C : Cell (SchFT K)} (c : C.Frames s i m)

lemma lens_pull (g : C ⟶ A) : a.lens.IsHom c.lens (pullMat s g a.b c.b) := by
  rw [← Along.pullMat_vert, ← changeField_self a.lens]
  exact lens_along ..

lemma lens_sq (g : C ⟶ A) (hg : Surjective (pullB (Sp.pt s) ℚ i g)) :
    c.lens.Subquotient a.lens :=
  .of_epi (lens_pull a c g) ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr hg)

lemma lens_sq_change (c : A.Frames s i m) : c.lens.Subquotient a.lens :=
  lens_sq a c (𝟙 A) (by simp [surjective_id])

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
