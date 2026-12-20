module
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Basic
public import OAI.NumberTheory.Transcendence.Deep.Et.CupMore
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.KummerRoot
import Mathlib.Order.KonigLemma


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open CategoryTheory AlgebraicGeometry
open Et Deep

section Coh
variable (k R : Type) [CommRing k] [CommRing R] (ℓ : ℕ) [Fact ℓ.Prime]

@[implicit_reducible] def etale : Coh k R where
  g X i := cohom R X.X i
  one X := constClass X.X 1
  cup _ := cupH
  one_cup _ := one_cupH
  assoc _ := cupH_assoc
  comm _ := cupH_comm
  pull f := pullH R f.hom

@[implicit_reducible] def etaleZ : Coh k ℤ_[ℓ] where
  g X i := cohomZ X.X ℓ i
  one X := oneZ X.X ℓ
  cup _ := cupZ ℓ
  one_cup _ := oneZ_cupTower ℓ
  assoc _ _ _ _ _ _ _ h h' e x y z := by
    simpa only [ATower.Hom.id_lim, LinearMap.id_apply] using
      (cupTower_assoc ℓ h h' e).lim x y z
  comm _ _ _ _ h x y := by
    simpa only [ATower.Hom.zsmul_lim, ATower.Hom.id_lim, LinearMap.smul_apply,
        LinearMap.id_apply, ATower.BiHom.flip_lim, LinearMap.flip_apply, Cx.sign] using
      ((cupTower_comm ℓ h).lim x y).symm
  pull f i := pullZ ℓ i f.hom

@[implicit_reducible] def etaleQ : Coh k ℚ_[ℓ] where
  g X i := cohomQ X.X ℓ i
  one X := oneQ X.X ℓ
  cup _ := cupQ ℓ
  one_cup _ := oneQ_cupTower ℓ
  assoc _ _ _ _ _ _ _ h h' e x y z := by
    simpa only [ATower.Hom.id_rat, LinearMap.id_apply] using
      (cupTower_assoc ℓ h h' e).rat x y z
  comm _ _ _ _ h x y := by
    simpa only [ATower.Hom.zsmul_rat, ATower.Hom.id_rat, LinearMap.smul_apply,
        LinearMap.id_apply, ATower.BiHom.flip_rat, LinearMap.flip_apply, Cx.sign] using
      ((cupTower_comm ℓ h).rat x y).symm
  pull f i := pullQ ℓ i f.hom

variable {k}

namespace etale

variable {X Y : SchFT k} {i j m : ℤ}

lemma one_eq (X : SchFT k) : (etale k R).one X = constClass X.X 1 := rfl

lemma cup_eq (X : SchFT k) (h : i+j=m) : (etale k R).cup X h = cupH h := rfl

lemma pull_eq (f : X ⟶ Y) : (etale k R).pull f i = pullH R f.hom i := rfl

lemma law (good : SchFT k → Prop) : (etale k R).Law good where
  pull_id {_} _ i := pullH_id i R
  pull_comp _ _ _ f g i := pullH_comp i R f.hom g.hom
  pull_one _ _ _ := pullH_constClass ..
  pull_cup _ _ f := pullH_cupH f.hom

end etale

namespace etaleZ

variable {X Y : SchFT k} {i j m : ℤ}

lemma one_eq (X : SchFT k) : (etaleZ k ℓ).one X = oneZ X.X ℓ := rfl

lemma cup_eq (X : SchFT k) (h : i+j=m) : (etaleZ k ℓ).cup X h = cupZ ℓ h := rfl

lemma pull_eq (f : X ⟶ Y) : (etaleZ k ℓ).pull f i = pullZ ℓ i f.hom := rfl

lemma law (good : SchFT k → Prop) : (etaleZ k ℓ).Law good where
  pull_id {X} _ i := by
    change (pullTower ℓ i (𝟙 X.X)).lim = _
    rw [pullTower_id, ATower.Hom.id_lim]
  pull_comp _ _ _ f g i := by
    change (pullTower ℓ i (f.hom ≫ g.hom)).lim = _
    rw [pullTower_comp, ATower.Hom.comp_lim]; rfl
  pull_one _ _ f := pullTower_oneZ ℓ f.hom
  pull_cup _ _ f _ _ _ h := (pullTower_cupTower ℓ f.hom h).lim

end etaleZ

namespace etaleQ

variable {X Y : SchFT k} {i j m : ℤ}

lemma one_eq (X : SchFT k) : (etaleQ k ℓ).one X = oneQ X.X ℓ := rfl

lemma cup_eq (X : SchFT k) (h : i+j=m) : (etaleQ k ℓ).cup X h = cupQ ℓ h := rfl

lemma pull_eq (f : X ⟶ Y) : (etaleQ k ℓ).pull f i = pullQ ℓ i f.hom := rfl

lemma law (good : SchFT k → Prop) : (etaleQ k ℓ).Law good where
  pull_id {X} _ i := by
    change (pullTower ℓ i (𝟙 X.X)).rat = _
    rw [pullTower_id, ATower.Hom.id_rat]
  pull_comp _ _ _ f g i := by
    change (pullTower ℓ i (f.hom ≫ g.hom)).rat = _
    rw [pullTower_comp, ATower.Hom.comp_rat]; rfl
  pull_one _ _ f := pullTower_oneQ ℓ f.hom
  pull_cup _ _ f _ _ _ h := (pullTower_cupTower ℓ f.hom h).rat

end etaleQ

end Coh

/-! ### Tate basis -/

/-- Compatible system of primitive ℓ-power roots of unity (primitive even
fiberwise), including invertibility of ℓ. -/
@[ext] structure EtBasis (ℓ : ℕ) (R : Type*) [CommRing R] where
  atLevel (a : ℕ) : KummerRoot (ℓ ^ a) R
  compat {a b : ℕ} (h : a ≤ b) :
    (atLevel b).lower (pow_dvd_pow ℓ h) = atLevel a

namespace EtBasis

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {ℓ : ℕ}
    (z : EtBasis ℓ R)

include z in
lemma invertible : IsUnit (ℓ : R) := by simpa using (z.atLevel 1).invertible

include z in
lemma ne_zero [Nontrivial R] : (ℓ : R) ≠ 0 := z.invertible.ne_zero

def map (f : R →+* S) : EtBasis ℓ S where
  atLevel a := (z.atLevel a).map f
  compat h := by rw [← KummerRoot.map_lower, z.compat h]

@[simp] lemma map_atLevel (f : R →+* S) (a) :
    (z.map f).atLevel a = (z.atLevel a).map f := rfl

@[simp] lemma map_id : z.map (.id R) = z := rfl

lemma map_comp (f : R →+* S) (g : S →+* T) :
    z.map (g.comp f) = (z.map f).map g := rfl

lemma nonempty_of_strict [StrictHenselian R] (h : IsUnit (ℓ : R)) :
    Nonempty (EtBasis ℓ R) := by
  let A (a : ℕ) := KummerRoot (ℓ^a) R
  have (a : ℕ) : Nonempty (A a) :=
    KummerRoot.nonempty_of_strict (by simpa using h.pow a)
  have (a : ℕ) : Finite (A a) := by
    let x : KummerRoot (ℓ^a) R := Classical.ofNonempty
    have := x.neZero
    exact Finite.of_surjective x.twist x.exists_twist
  obtain ⟨x,hx⟩ := exists_seq_forall_proj_of_forall_finite (α := A)
    (fun h x => x.lower (pow_dvd_pow ℓ h))
    (by
      intro i a
      apply KummerRoot.ext
      rw [KummerRoot.ζ_lower, Nat.div_self a.pos, pow_one])
    (by
      intro i j k hij hjk a
      apply KummerRoot.ext
      rw [KummerRoot.ζ_lower, KummerRoot.ζ_lower, KummerRoot.ζ_lower, ← pow_mul,
        ← Nat.mul_div_assoc _ (pow_dvd_pow ℓ hij),
        Nat.div_mul_cancel (pow_dvd_pow ℓ hjk)]) (fun _ _ => Set.toFinite _)
  exact ⟨⟨x,fun h => hx h⟩⟩

lemma nonempty {K : Type*} [Field K] [IsSepClosed K] (h : (ℓ : K) ≠ 0) :
    Nonempty (EtBasis ℓ K) :=
  nonempty_of_strict (isUnit_iff_ne_zero.mpr h)

private lemma lower_twist {m n : ℕ} (x : KummerRoot n R) (u : (ZMod n)ˣ) (h : m ∣ n) :
    (x.twist u).lower h =
      (x.lower h).twist (Units.map (ZMod.castHom h (ZMod m)).toMonoidHom u) := by
  apply KummerRoot.ext
  exact ((congrArg Units.val (x.exp_lower h u)).symm)

private lemma ktwist_injective [Nontrivial R] {n : ℕ} (x : KummerRoot n R) :
    Function.Injective x.twist := by
  intro u v h
  replace h := congrArg KummerRoot.unit h
  rw [KummerRoot.unit_twist, KummerRoot.unit_twist] at h
  exact Units.ext (x.exp_injective h)

variable [Fact ℓ.Prime]

def twist (u : ℤ_[ℓ]ˣ) : EtBasis ℓ R where
  atLevel a := (z.atLevel a).twist (Units.map (PadicInt.toZModPow a).toMonoidHom u)
  compat h := by
    rw [lower_twist, z.compat h]
    exact congrArg _ (Units.ext (PadicInt.cast_toZModPow _ _ h _))

@[simp] lemma twist_atLevel (u : ℤ_[ℓ]ˣ) (a) :
    (z.twist u).atLevel a =
      (z.atLevel a).twist (Units.map (PadicInt.toZModPow a).toMonoidHom u) := rfl

lemma map_twist (f : R →+* S) (u : ℤ_[ℓ]ˣ) :
    (z.twist u).map f = (z.map f).twist u := by
  apply EtBasis.ext
  exact funext fun a => KummerRoot.map_twist ..

lemma twist_injective [Nontrivial R] : Function.Injective z.twist := by
  intro u v h
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro a
  have h' := congrArg (fun t => t.atLevel a) h
  dsimp only [twist_atLevel] at h'
  exact congrArg Units.val (ktwist_injective _ h')

lemma exists_twist [IsLocalRing R] (z' : EtBasis ℓ R) :
    ∃ u, z.twist u = z' := by
  choose u hu using fun n => (z.atLevel n).exists_twist (z'.atLevel n)
  have coh {i j : ℕ} (h : i ≤ j) :
      Units.map (ZMod.castHom (pow_dvd_pow ℓ h) _).toMonoidHom (u j) = u i := by
    apply ktwist_injective (z.atLevel i)
    rw [hu, ← z.compat h, ← lower_twist, hu, z'.compat h]
  let a : (ATower.base ℓ).Lim :=
    ⟨fun i => u i, fun h => congrArg Units.val (coh h)⟩
  let b : (ATower.base ℓ).Lim :=
    ⟨fun i => ↑((u i)⁻¹), fun {i j} h => by
      have : Units.map (ZMod.castHom (pow_dvd_pow ℓ h) _).toMonoidHom (u j)⁻¹ =
          (u i)⁻¹ := by rw [map_inv, coh h]
      exact congrArg Units.val this⟩
  obtain ⟨x,hx⟩ := (ATower.baseLift_bijective ℓ).2 a
  obtain ⟨y,hy⟩ := (ATower.baseLift_bijective ℓ).2 b
  have xres (i) : PadicInt.toZModPow i x = u i := congrArg (fun t => t.val i) hx
  have yres (i) : PadicInt.toZModPow i y = ↑(u i)⁻¹ := congrArg (fun t => t.val i) hy
  have h : x*y = 1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro i
    rw [map_mul, map_one, xres, yres]
    exact (u i).mul_inv
  refine ⟨⟨x,y,h,(mul_comm _ _).trans h⟩, ?_⟩
  apply EtBasis.ext
  funext i
  rw [twist_atLevel, ← hu]
  exact congrArg _ (Units.ext (xres i))

lemma exists_of_map [StrictHenselian R] [IsLocalRing S]
    (h : IsUnit (ℓ : R)) (f : R →+* S) (t : EtBasis ℓ S) :
    ∃ r : EtBasis ℓ R, r.map f = t := by
  obtain ⟨z⟩ := nonempty_of_strict h
  obtain ⟨u, hu⟩ := (z.map f).exists_twist t
  exact ⟨z.twist u, (map_twist ..).trans hu⟩

end EtBasis

/-! ### Change of coefficients -/

namespace etaleZ

variable {k : Type} [CommRing k] (ℓ : ℕ) [Fact ℓ.Prime]
  (a : ℕ) {i j m : ℤ} {X Y : SchFT k}

/-- Projection to level ℓ^a. -/
def level (X : SchFT k) (i : ℤ) :
    (etaleZ k ℓ).g X i →ₛₗ[PadicInt.toZModPow (p := ℓ) a] (etale k (ZMod (ℓ^a))).g X i where
  toFun x := (tower X.X ℓ i).proj a x
  map_add' := map_add _
  map_smul' r x := by rfl

def toQ (X : SchFT k) (i : ℤ) :
    (etaleZ k ℓ).g X i →ₛₗ[algebraMap ℤ_[ℓ] ℚ_[ℓ]] (etaleQ k ℓ).g X i where
  toFun := (tower X.X ℓ i).toRat
  map_add' := map_add _
  map_smul' r x := by
    rw [map_smul]
    exact (algebraMap_smul ℚ_[ℓ] r ((tower X.X ℓ i).toRat x)).symm

lemma level_one (X : SchFT k) :
    level ℓ a X 0 ((etaleZ k ℓ).one X) = (etale k (ZMod (ℓ ^ a))).one X :=
  oneZ_apply ℓ a

lemma level_cup (h : i+j=m) (x : (etaleZ k ℓ).g X i) (y : (etaleZ k ℓ).g X j) :
    level ℓ a X m ((etaleZ k ℓ).cup X h x y) =
      (etale k (ZMod (ℓ ^ a))).cup X h (level ℓ a X i x) (level ℓ a X j y) :=
  rfl

lemma level_pull (f : X ⟶ Y) (x : (etaleZ k ℓ).g Y i) :
    level ℓ a X i ((etaleZ k ℓ).pull f i x) =
      (etale k (ZMod (ℓ ^ a))).pull f i (level ℓ a Y i x) :=
  rfl

lemma toQ_one (X : SchFT k) :
    toQ ℓ X 0 ((etaleZ k ℓ).one X) = (etaleQ k ℓ).one X :=
  rfl

lemma toQ_cup (h : i+j=m) (x : (etaleZ k ℓ).g X i) (y : (etaleZ k ℓ).g X j) :
    toQ ℓ X m ((etaleZ k ℓ).cup X h x y) =
      (etaleQ k ℓ).cup X h (toQ ℓ X i x) (toQ ℓ X j y) :=
  ((cupTower ℓ h).rat_toRat x y).symm

lemma toQ_pull (f : X ⟶ Y) (x : (etaleZ k ℓ).g Y i) :
    toQ ℓ X i ((etaleZ k ℓ).pull f i x) =
      (etaleQ k ℓ).pull f i (toQ ℓ Y i x) :=
  ((pullTower ℓ i f.hom).rat_toRat x).symm

lemma level_ext {x y : (etaleZ k ℓ).g X i}
    (h : ∀ n, level ℓ n X i x = level ℓ n X i y) :
    x = y :=
  ATower.Lim.ext h

lemma exists_smul_toQ (y : (etaleQ k ℓ).g X i) :
    ∃ a : ℚ_[ℓ], ∃ x, y = a • toQ ℓ X i x :=
  (tower X.X ℓ i).exists_smul_toRat y

end etaleZ

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
