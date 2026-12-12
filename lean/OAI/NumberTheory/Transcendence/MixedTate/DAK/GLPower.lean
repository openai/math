module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreBMat
public import OAI.NumberTheory.Transcendence.MixedTate.DA.MoreSite
public import OAI.NumberTheory.Transcendence.Geo.Point.AffSpace
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-!
# The scheme representing GL^n on SmFT
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

open Modular.Segre.BMat

namespace GLPower

variable (k : Type) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ)

@[implicit_reducible] def matrixSpace : SmFT k where
  toSFT := SFT.affSpace (Fin n × ι × ι) (Sp k)

section
variable {k ι n} {X Y : SmFT k}

def vec (f : X ⟶ matrixSpace k ι n) (p : Fin n) : Matrix ι ι (Func X) :=
  Matrix.of fun i j => f.base.affCoord (p,i,j)

omit [DecidableEq ι] in
lemma vec_comp (f : X ⟶ Y) (g : Y ⟶ matrixSpace k ι n) (p : Fin n) :
    vec (f ≫ g) p = (vec g p).map (RingMap f) := rfl

omit [DecidableEq ι] in
lemma bijective_vec :
    Function.Bijective (fun f : X ⟶ matrixSpace k ι n => vec f) := by
  constructor
  · intro f g h
    apply SmFT.Hom.ext
    apply SFT.affSpace_ext
    rintro ⟨p,i,j⟩
    exact congrArg (fun V => V p i j) h
  · intro V
    let v : Fin n × ι × ι → Func X := fun t => V t.1 t.2.1 t.2.2
    refine ⟨⟨X.toSFT.toAffSpace v⟩, ?_⟩
    refine funext fun p => Matrix.ext fun i j => ?_
    exact congrFun (X.toSFT.affCoord_toAffSpace v) (p,i,j)

def discr (f : X ⟶ matrixSpace k ι n) : Func X :=
  ∏ p, (vec f p).det

lemma discr_comp (f : X ⟶ Y) (g : Y ⟶ matrixSpace k ι n) :
    discr (f ≫ g) = RingMap f (discr g) := by
  simp [discr, vec_comp, RingHom.map_det]

end

def good : (matrixSpace k ι n).X.Opens :=
  (matrixSpace k ι n).X.basicOpen (discr (𝟙 _))

@[implicit_reducible] def obj : SmFT k := (matrixSpace k ι n).openSub (good k ι n)

variable {k ι n}

abbrev immersion : obj k ι n ⟶ matrixSpace k ι n :=
  SmFT.openImm _ _

variable {X : SmFT k}

lemma good_iff (f : X ⟶ matrixSpace k ι n) :
    ⊤ ≤ f.base.hom ⁻¹ᵁ good k ι n ↔ ∀ p, IsUnit (vec f p) := by
  have h := discr_comp f (𝟙 _)
  rw [Category.comp_id] at h
  rw [good, Scheme.Hom.preimage_basicOpen_top]
  change ⊤ ≤ X.X.basicOpen (RingMap f _) ↔ _
  rw [← h]
  trans IsUnit (discr f)
  · constructor
    · intro h
      apply RingedSpace.isUnit_of_isUnit_germ X.X.toRingedSpace
      intro x hx
      exact (X.X.mem_basicOpen_top _ x).mp (h hx)
    · intro h
      exact (X.X.basicOpen_of_isUnit h).ge
  · simp [discr, IsUnit.prod_iff, Matrix.isUnit_iff_isUnit_det]

lemma immersion_unit : ∀ p, IsUnit (vec (immersion (k := k) (ι := ι) (n := n)) p) :=
  (good_iff _).mp (fun x _ => x.prop)

variable (k ι n) in
def point (p : Fin n) : GL ι (Func (obj k ι n)) := (immersion_unit p).unit

lemma point_map (f : X ⟶ obj k ι n) (p : Fin n) :
    (GLMap f (point k ι n p)).val = vec (f ≫ immersion) p := rfl

lemma represents (X : SmFT k) :
    Function.Bijective (fun f : X ⟶ obj k ι n => fun p => GLMap f (point k ι n p)) := by
  constructor
  · intro f g h
    apply (cancel_mono immersion).mp
    exact bijective_vec.injective (funext fun p => congrArg Units.val (congrFun h p))
  · intro M
    obtain ⟨f,h⟩ := bijective_vec.surjective (fun p => (M p).val)
    dsimp only at h
    have hh := (good_iff f).mpr (by rw [h]; exact fun p => (M p).isUnit)
    refine ⟨f.openLift _ hh, funext fun p => Units.ext ?_⟩
    rw [point_map, immersion, SmFT.Hom.openLift_imm, h]

end GLPower
end OAI.NumberTheory.Transcendence.MixedTate.DAK
