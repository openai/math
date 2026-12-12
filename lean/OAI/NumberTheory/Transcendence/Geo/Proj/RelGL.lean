module

public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Projective linear automorphisms over a ring
-/

public section
noncomputable section

open CategoryTheory
open scoped Matrix

namespace AlgebraicGeometry.PSpace

variable {ι R A : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing A]

local notation "P" => rel ι (Sp R)

theorem matInj_GL (g : GL ι R) : MatInj g.val :=
  MatInj.of_left _ g.inv_val

/-- Projective linear transformation, acting on column vectors. -/
def relGL (g : GL ι R) : P ⟶ P :=
  relMat _ ((matInj_GL g).map Sp.global.toRingHom)

@[simp] theorem relGL_one : relGL (1 : GL ι R) = 𝟙 _ := by
  unfold relGL
  convert relMat_one using 1
  congr 1
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem relGL_mul (g h : GL ι R) :
    relGL (g*h) = relGL h ≫ relGL g := by
  rw [relGL, relGL, relGL, ← relMat_mul]
  congr 1
  exact Matrix.map_mul

@[reassoc (attr := simp)] theorem relGL_inv_comp (g : GL ι R) :
    relGL g⁻¹ ≫ relGL g = 𝟙 _ := by
  rw [← relGL_mul, mul_inv_cancel, relGL_one]

@[reassoc (attr := simp)] theorem relGL_comp_inv (g : GL ι R) :
    relGL g ≫ relGL g⁻¹ = 𝟙 _ := by
  rw [← relGL_mul, inv_mul_cancel, relGL_one]

instance (g : GL ι R) : IsIso (relGL g) :=
  ⟨_, relGL_comp_inv g, relGL_inv_comp g⟩

theorem relCart_comm_relGL (g : GL ι R) (a : R →+* A) :
    (relCart ι (Sp.map a)).Comm (relCart ι (Sp.map a))
      (relGL (Matrix.GeneralLinearGroup.map a g)) (relGL g) := by
  unfold relGL
  convert relCart_comm_relMat (Sp.map a) _ ((matInj_GL g).map Sp.global.toRingHom) using 1
  congr 1
  ext i j
  change Sp.global (a (g i j)) = (Sp.map a).appTop (Sp.global (g i j))
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom a)) (g i j)

theorem hasCoords_relGL (g : GL ι R) :
    HasCoords ((relGL g).hom ≫ relSnd _ _)
      (g.val.map (P).π.spCoord *ᵥ relX (Sp R)) := by
  have e : (((g.val.map Sp.global.toRingHom).map (P).π.appTop.hom).map
      (P).X.toSpecΓ.spCoord) = g.val.map (P).π.spCoord := by
    ext i j x
    change (P).X.toSpecΓ.spCoord ((P).π.app ⊤ (Sp.global (g i j))) x =
      (P).π.spCoord (g i j) x
    erw [Scheme.Hom.spCoord_toSpecΓ, Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply,
      Sp.raw_eq_germ, Scheme.Hom.mapOs_germOs]
    rfl
  rw [← e]
  exact hasCoords_relMat ..

theorem HasCoords.relGL {T : Scheme.{0}} {a : T ⟶ (P).X} {s}
    (h : HasCoords (a ≫ relSnd _ _) s) (g : GL ι R) :
    HasCoords (a ≫ (relGL g).hom ≫ relSnd _ _)
      (g.val.map (a ≫ (P).π).spCoord *ᵥ s) := by
  obtain ⟨u, hu⟩ := ((hasCoords_relX (Sp R)).comp a).exists_scale h
  replace hu : u.val • (a.rawMap ∘ relX (Sp R)) = s := funext hu
  apply ((hasCoords_relGL g).comp a).scale_of u
  intro i
  erw [← hu, Matrix.mulVec_smul, RingHom.map_mulVec,
    show (g.val.map (P).π.spCoord).map a.rawMap =
      g.val.map (a ≫ (P).π).spCoord by ext; simp [Scheme.Hom.comp_spCoord]]
  rfl

theorem HasCoords.comp_relGL {T : SFT (Sp R)} {a : T ⟶ P} {s}
    (h : HasCoords (a.hom ≫ relSnd _ _) s) (g : GL ι R) :
    HasCoords ((a ≫ PSpace.relGL g).hom ≫ relSnd _ _)
      (g.val.map T.π.spCoord *ᵥ s) := by
  simpa only [SFT.comp_hom, Category.assoc, a.over] using h.relGL g

theorem Rep.relGL {s : (Sp R).pt A} {x : (P).pt s} {v}
    (hx : Rep (relPt x) v) (g : GL ι R) :
    Rep (relPt ((relGL g).pt x)) (g.val.map s.toRingHom *ᵥ v) := by
  rw [rep_iff_hasCoords]
  have hc (a : R) : s.hom.spCoord a = Sp.raw (s.toRingHom a) := by
    obtain ⟨b, rfl⟩ := Sp.ptEquiv.symm.surjective s
    change (Sp.pt b).hom.spCoord a = Sp.raw ((Sp.pt b).toRingHom a)
    simpa [Scheme.Hom.spCoord_def, Sp.hom_pt] using
      Scheme.Hom.spCoord_comp_map (𝟙 (Sp A)) b a
  have he : (g.val.map s.toRingHom).map Sp.raw = g.val.map s.hom.spCoord := by
    ext; simp [hc]
  simp only [RingHom.map_mulVec, he]
  change HasCoords ((x.val.hom ≫ _) ≫ _) _
  rw [Category.assoc]
  have hy : HasCoords (x.val.hom ≫ relSnd _ _) (Sp.raw ∘ v) := hx.hasCoords
  simpa only [show x.val.hom ≫ (P).π = s.hom from congrArg Scheme.pt.hom x.property]
    using hy.relGL g

theorem relGL_eq_of_scalar {g h : GL ι R} (u : Rˣ)
    (e : u.val • g.val = h.val) : relGL g = relGL h := by
  have : h.val.map (P).π.spCoord =
      (P).π.spCoord u • (g.val.map (P).π.spCoord) := by
    ext; simp [← e]
  refine rel_ext (HasCoords.unique ?_ (hasCoords_relGL h))
  erw [this, Matrix.smul_mulVec]
  exact (hasCoords_relGL g).scale_of
    (Units.map (P).π.spCoord.toMonoidHom u) (fun _ => rfl)

end AlgebraicGeometry.PSpace
