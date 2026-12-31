module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Canal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis

/-!
# Scaling over a variable base
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space
variable {A B : R.Alg}

namespace Lake

variable (f : Fan S) {T : Space R.k} (a : T ⟶ R.line)

def coil : T ×ₛ R.meadow S.Rung ⟶ T ×ₛ R.meadow S.Rung where
  app z := (z.1,tilt f (a.app z.1) z.2)
  naturality φ z := Prod.ext rfl (by
    change tilt f (a.app (T.map φ _)) _ = (R.meadow S.Rung).map φ (tilt _ _ _)
    erw [tilt_map,a.naturality]; rfl)

def twirl (b : A) (v : S.Rung → A) : S.Rung → A :=
  lace fun i j => b ^ (f.b i : ℕ) * row v i j

lemma twirl_inv (b c : A) (h : b*c=1) (v : S.Rung → A) :
    twirl f b (twirl f c v) = v := by
  apply row_ext; intro i; funext j
  simp [twirl,row_lace,← mul_assoc,← mul_pow,h]

def windUp : T ×ₛ R.unitFlat S.Rung ⟶ T ×ₛ R.unitFlat S.Rung where
  app z := (z.1,(),twirl f (CC.proj _ (a.app z.1)) z.2.2)
  naturality {A B} φ z := Prod.ext rfl (Prod.ext rfl (by
    change twirl f (CC.proj B (a.app (T.map φ _))) _ = φ ∘ twirl f _ _
    rw [a.naturality,proj_map]
    apply row_ext; intro i; funext j
    change _ = φ.hom (row (twirl f _ _) i j)
    simp only [twirl,row_lace,map_mul,map_pow]
    rfl))

set_option backward.isDefEq.respectTransparency.types false in
lemma coil_over :
    coil f a ≫ nd T (R.meadowFlat _) = nd T (R.meadowFlat _) ≫ windUp f a := by
  ext A z : 2
  refine Prod.ext rfl ?_
  change (R.meadowFlat _).app (tilt f _ _) =
    ((),twirl f _ ((R.meadowFlat _).app _).2)
  rw [Ground.meadowFlat_app,Ground.meadowFlat_app]
  refine Prod.ext rfl (row_ext fun i => funext fun j => ?_)
  change CC.proj A (row (tilt f _ _) i j) = row (twirl f _ _) i j
  simp only [tilt,twirl,row_lace,map_mul,map_pow]
  rfl

def CurrentUnit : Prop :=
  ∀ {A : R.Alg} (z : T A), IsUnit (M:=R.Coord A) (a.app z : R.Coord A)

variable {a}

lemma CurrentUnit.coil_iso (h : CurrentUnit a) : IsIso (coil f a) := by
  rw [Space.isIso_iff_bijective]
  intro A
  let g (z : (T ×ₛ R.meadow S.Rung) A) : (T ×ₛ R.meadow S.Rung) A :=
    (z.1, tilt f (Ring.inverse (show R.Coord A from a.app z.1)) z.2)
  refine ⟨Function.LeftInverse.injective (g := g) (fun z => Prod.ext rfl ?_),
    fun z => ⟨g z,Prod.ext rfl ?_⟩⟩
  · change tilt f _ (tilt f _ _) = _
    erw [tilt_mul,Ring.inverse_mul_cancel _ (h _),tilt_one]
  · change tilt f _ (tilt f _ _) = _
    erw [tilt_mul,Ring.mul_inverse_cancel _ (h _),tilt_one]

lemma CurrentUnit.wind_iso (h : CurrentUnit a) : IsIso (windUp f a) := by
  rw [Space.isIso_iff_bijective]
  intro A
  let g (z : (T ×ₛ R.unitFlat S.Rung) A) : (T ×ₛ R.unitFlat S.Rung) A :=
    (z.1,(), twirl f (Ring.inverse (CC.proj A (a.app z.1))) z.2.2)
  exact ⟨Function.LeftInverse.injective (g := g) (fun z => Prod.ext rfl (Prod.ext rfl
    (twirl_inv f _ _ (Ring.inverse_mul_cancel _ ((h z.1).map (CC.proj _))) _))),
    fun z => ⟨g z,Prod.ext rfl (Prod.ext rfl
      (twirl_inv f _ _ (Ring.mul_inverse_cancel _ ((h z.1).map (CC.proj _))) _))⟩⟩

lemma CurrentUnit.canal
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [FlatBasic R.k] [R.Basis]
    (h : CurrentUnit a) (x : AbsOp T) (rt : BRep (toPt T)) :
    Canal (basin x (R.meadowOp _)) (basin x (R.meadowOp _)) (coil f a) := by
  have := h.coil_iso f
  have := h.wind_iso f
  rw [Ground.meadowOp_eq]
  exact Canal.fiber x rt _ _ _ (Ground.Basis.ordinary _).flat rfl (coil_over f a)

def spool (h : CurrentUnit a) : T ⟶ R.line where
  app {A} z := (show R.Coord A from Ring.inverse (f.sprout (show R.Coord A from a.app z)))
  naturality {A B} φ z := by
    let p := (core.map R.p φ).hom
    let y := f.sprout (show R.Coord A from a.app z)
    have u := sprout_unit f (h z)
    rw [a.naturality]
    change Ring.inverse (f.sprout (p _)) = p (Ring.inverse y)
    erw [← sprout_map]
    apply (u.map p).mul_right_inj.mp
    rw [Ring.mul_inverse_cancel _ (u.map p),← map_mul,Ring.mul_inverse_cancel _ u,map_one]

lemma CurrentUnit.spools (h : CurrentUnit a) : CurrentUnit (spool f h) :=
  fun {_} z => isUnit_iff_exists_inv.mpr ⟨_,Ring.inverse_mul_cancel _ (sprout_unit f (h z))⟩

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
