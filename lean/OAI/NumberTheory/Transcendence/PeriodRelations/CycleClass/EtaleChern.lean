module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Etale
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Etale
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.BundleFormula

/-!
# Étale first Chern classes

Convenient wrappers into `Coh` and passage to ℤℓ, ℚℓ.
Also states the projective bundle theorem `EtaleBundleFormula`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open Et

variable {k K : Type} [CommRing k] [CommRing K]
variable {X Y : SchFT k} {Z : SchFT K}

namespace etale

variable {n : ℕ} (z : KummerRoot n k)

/-- First Chern class, with ℤ/n coefficients. -/
def c1 : (etale k (ZMod n)).C1 :=
  fun X => (z.sp.pull X.π).c1

lemma c1_iso {L M : X.X.Line} (h : L.Isomorphic M) : c1 z X L = c1 z X M :=
  (z.sp.pull X.π).c1_eq h

lemma c1_mul (L M : X.X.Line) : c1 z X (L*M) = c1 z X L + c1 z X M :=
  (z.sp.pull X.π).c1_mul L M

lemma pull_c1 (f : X ⟶ Y) (L : Y.X.Line) :
    (etale k (ZMod n)).pull f 2 (c1 z Y L) = c1 z X (f.hom.lineMap L) := by
  rw [c1, pull_eq, KummerRoot.pull_c1, ← KummerRoot.pull_comp, f.over]; rfl

lemma c1Law (good : SchFT k → Prop) : (etale k (ZMod n)).C1Law (c1 z) good where
  iso _ _ _ := c1_iso z
  mul _ := c1_mul z
  pull _ _ := pull_c1 z

lemma pull_c1_map (g : k →+* K) (f : Z.X ⟶ X.X)
    (h : f ≫ X.π = Z.π ≫ Sp.map g) (L : X.X.Line) :
    pullH (ZMod n) f 2 (c1 z X L) = c1 (z.map g) Z (f.lineMap L) := by
  rw [c1, KummerRoot.pull_c1, ← KummerRoot.pull_comp, h, KummerRoot.pull_comp,
    KummerRoot.pull_sp]
  rfl

lemma c1_lower {m} (d : m ∣ n) (L : X.X.Line) :
    c1 (z.lower d) X L =
      (post X.X (ZMod.castHom d (ZMod m)).toAddMonoidHom).H 2 (c1 z X L) := by
  rw [c1, ← KummerRoot.lower_sp, ← KummerRoot.lower_pull, KummerRoot.c1_lower]
  rfl

lemma c1_twist (u : (ZMod n)ˣ) (L : X.X.Line) :
    c1 (z.twist u) X L = (↑u⁻¹ : ZMod n) • c1 z X L := by
  rw [c1, ← KummerRoot.twist_sp, ← KummerRoot.twist_pull, KummerRoot.c1_twist]
  rfl

end etale

variable {ℓ : ℕ} [Fact ℓ.Prime] (z : EtBasis ℓ k)

namespace etaleZ

/-- First Chern class, with ℤℓ coefficients. -/
def c1 : (etaleZ k ℓ).C1 := fun X L =>
  ⟨fun a => etale.c1 (z.atLevel a) X L, fun {a b} h => by
    have e := etale.c1_lower (z.atLevel b) (pow_dvd_pow ℓ h) L
    rw [z.compat h] at e
    exact e.symm⟩

lemma level_c1 (L : X.X.Line) (a : ℕ) :
    level ℓ a X 2 (c1 z X L) = etale.c1 (z.atLevel a) X L :=
  rfl

lemma c1_iso {L M : X.X.Line} (h : L.Isomorphic M) : c1 z X L = c1 z X M :=
  level_ext ℓ fun a => etale.c1_iso (z.atLevel a) h

lemma c1_mul (L M : X.X.Line) : c1 z X (L*M) = c1 z X L + c1 z X M :=
  level_ext ℓ fun a => etale.c1_mul (z.atLevel a) L M

lemma pull_c1 (f : X ⟶ Y) (L : Y.X.Line) :
    (etaleZ k ℓ).pull f 2 (c1 z Y L) = c1 z X (f.hom.lineMap L) :=
  level_ext ℓ fun a => etale.pull_c1 (z.atLevel a) f L

lemma c1Law (good : SchFT k → Prop) : (etaleZ k ℓ).C1Law (c1 z) good where
  iso _ _ _ := c1_iso z
  mul _ := c1_mul z
  pull _ _ := pull_c1 z

lemma pull_c1_map (g : k →+* K) (f : Z.X ⟶ X.X)
    (h : f ≫ X.π = Z.π ≫ Sp.map g) (L : X.X.Line) :
    pullZ ℓ 2 f (c1 z X L) = c1 (z.map g) Z (f.lineMap L) :=
  level_ext (X := Z) ℓ fun a => etale.pull_c1_map (z.atLevel a) g f h L

lemma c1_twist (u : ℤ_[ℓ]ˣ) (L : X.X.Line) :
    c1 (z.twist u) X L = (↑u⁻¹ : ℤ_[ℓ]) • c1 z X L := by
  apply level_ext ℓ
  intro a
  rw [level_c1, EtBasis.twist_atLevel, etale.c1_twist, ← map_inv]
  rfl

end etaleZ

namespace etaleQ

/-- First Chern class, with ℚℓ coefficients. -/
def c1 : (etaleQ k ℓ).C1 := fun X L =>
  etaleZ.toQ ℓ X 2 (etaleZ.c1 z X L)

end etaleQ

open etaleZ in
lemma etaleZ.toQ_c1 (L : X.X.Line) :
    toQ ℓ X 2 (c1 z X L) = etaleQ.c1 z X L := rfl

namespace etaleQ

lemma c1_iso {L M : X.X.Line} (h : L.Isomorphic M) : c1 z X L = c1 z X M :=
  congrArg (etaleZ.toQ ℓ X 2) (etaleZ.c1_iso z h)

lemma c1_mul (L M : X.X.Line) : c1 z X (L*M) = c1 z X L + c1 z X M := by
  simp only [c1, etaleZ.c1_mul, map_add]

lemma pull_c1 (f : X ⟶ Y) (L : Y.X.Line) :
    (etaleQ k ℓ).pull f 2 (c1 z Y L) = c1 z X (f.hom.lineMap L) := by
  simp only [c1, ← etaleZ.toQ_pull, etaleZ.pull_c1]

lemma c1Law (good : SchFT k → Prop) : (etaleQ k ℓ).C1Law (c1 z) good where
  iso _ _ _ := c1_iso z
  mul _ := c1_mul z
  pull _ _ := pull_c1 z

lemma pull_c1_map (g : k →+* K) (f : Z.X ⟶ X.X)
    (h : f ≫ X.π = Z.π ≫ Sp.map g) (L : X.X.Line) :
    pullQ ℓ 2 f (c1 z X L) = c1 (z.map g) Z (f.lineMap L) :=
  ((pullTower ℓ 2 f).rat_toRat _).trans
    (congrArg (etaleZ.toQ ℓ Z 2) (etaleZ.pull_c1_map z g f h L))

lemma c1_twist (u : ℤ_[ℓ]ˣ) (L : X.X.Line) :
    c1 (z.twist u) X L =
      algebraMap ℤ_[ℓ] ℚ_[ℓ] (↑u⁻¹ : ℤ_[ℓ]) • c1 z X L := by
  simp only [c1, etaleZ.c1_twist, map_smulₛₗ]

end etaleQ

class EtaleBundleFormula : Prop where
  finite {k : Type} [CommRing k] {n : ℕ} (z : KummerRoot n k) (good : SchFT k → Prop) :
    (etale k (ZMod n)).BundleFormula (etale.c1 z) good
  integral {k : Type} [CommRing k] {ℓ : ℕ} [Fact ℓ.Prime]
      (z : EtBasis ℓ k) (good : SchFT k → Prop) :
    (etaleZ k ℓ).BundleFormula (etaleZ.c1 z) good
  rational {k : Type} [CommRing k] {ℓ : ℕ} [Fact ℓ.Prime]
      (z : EtBasis ℓ k) (good : SchFT k → Prop) :
    (etaleQ k ℓ).BundleFormula (etaleQ.c1 z) good

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
