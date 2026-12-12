module

public import OAI.NumberTheory.Transcendence.Geo.An.Sol
public import OAI.NumberTheory.Transcendence.Geo.An.Plots

/-!
# The solution space as a fiber of a map on scheme points
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Sol

universe u
variable {R A B C D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra R A] [Algebra R B] {ι : R →+* C}

/-- The point of Sp A induced by a solution. -/
def pt (x : Sol ι A) : (Sp A).pt C := Sp.pt x.toRingHom

@[simp]
theorem toRingHom_pt (x : Sol ι A) : x.pt.toRingHom = x.toRingHom :=
  Sp.toRingHom_pt _

theorem pt_over (x : Sol ι A) : (Sp.map (algebraMap R A)).pt x.pt = Sp.pt ι := by
  have h : x.toRingHom.comp (algebraMap R A) = ι := RingHom.ext x.commutes
  rw [Sp.map_pt, toRingHom_pt, h]

@[simp]
theorem pt_map (x : Sol ι A) (σ : C →+* D) :
    (x.map σ).pt = x.pt.map σ :=
  (Sp.pt_map x.toRingHom σ).symm

theorem pt_comp (x : Sol ι B) (f : A →ₐ[R] B) :
    (x.comp f).pt = (Sp.map f.toRingHom).pt x.pt := by
  rw [Sp.map_pt, toRingHom_pt]
  rfl

theorem pt_injective : Function.Injective (pt : Sol ι A → _) := by
  intro x y h
  have he : x.toRingHom = y.toRingHom := by rw [← toRingHom_pt, h, toRingHom_pt]
  exact Sol.ext fun a => DFunLike.congr_fun he a

/-- Solution associated to a point over ι. -/
def ofPt (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) :
    Sol ι A where
  toRingHom := x.toRingHom
  commutes' := by
    have he := congrArg Scheme.pt.toRingHom h
    rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt] at he
    exact fun r => DFunLike.congr_fun he r

@[simp]
theorem ofPt_apply (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) (a : A) :
    ofPt x h a = x.toRingHom a := rfl

@[simp]
theorem pt_ofPt (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) :
    (ofPt x h).pt = x := Sp.pt_toRingHom x

@[simp]
theorem ofPt_pt (x : Sol ι A) : ofPt x.pt x.pt_over = x :=
  pt_injective (pt_ofPt _ _)

def ptEquiv (ι : R →+* C) (A : Type u) [CommRing A] [Algebra R A] :
    Sol ι A ≃ {x : (Sp A).pt C // (Sp.map (algebraMap R A)).pt x = Sp.pt ι} where
  toFun x := ⟨x.pt, x.pt_over⟩
  invFun x := ofPt x.1 x.2
  left_inv := ofPt_pt
  right_inv _ := Subtype.ext (pt_ofPt _ _)

end OAI.NumberTheory.Transcendence.Sol

namespace OAI.NumberTheory.Transcendence.Sol

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : R →+* ℂ} {k : Reg}

@[fun_prop]
theorem regAt_pt (x : Sol ι A) : RegAt k pt x :=
  Sp.regAt_pt_iff.mpr (regAt_coe_iff.mpr regAt_id)

theorem regAt_ptEquiv (x : Sol ι A) : RegAt k (ptEquiv ι A) x :=
  regAt_subtype.mpr (regAt_pt _)

theorem regAt_ptEquiv_symm
    (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    RegAt k (ptEquiv ι A).symm x :=
  regAt_coe_iff.mp ((Sp.regAt_toRingHom _).comp regAt_subtype_val)

/-- Analytic comparison between the solution space over ℂ and the relative point space. -/
def ptHomeo (ι : R →+* ℂ) (A : Type) [CommRing A] [Algebra R A] :
    Sol ι A ≃ₜ (Sp.map (algebraMap R A)).An (Sp.pt ι) where
  toEquiv := ptEquiv ι A
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_ptEquiv (k := .hol) _).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_ptEquiv_symm (k := .hol) _).continuousAt

theorem regAt_ptHomeo (x : Sol ι A) : RegAt k (ptHomeo ι A) x := regAt_ptEquiv _

theorem regAt_ptHomeo_symm (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    RegAt k (ptHomeo ι A).symm x := regAt_ptEquiv_symm _

@[simp]
theorem ptHomeo_apply_val (x : Sol ι A) :
    (ptHomeo ι A x).val = x.pt := rfl

@[simp]
theorem pt_ptHomeo_symm (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    ((ptHomeo ι A).symm x).pt = x.val :=
  pt_ofPt x.val x.property

@[simp]
theorem ptHomeo_symm_apply_apply (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) (a : A) :
    (ptHomeo ι A).symm x a = x.val.toRingHom a := rfl

end OAI.NumberTheory.Transcendence.Sol
