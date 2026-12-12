module

public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramLinear
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushCx

/-!
# Pulling coefficients back

An arrow is `IsPull` (cartesian) when it identifies the target coefficients
with the pullback of the source, tested as pointwise bijection on stalks.
We give its universal property: arrows `factor` when their bases do.
(With our directions this is really cocartesianness.)

We also construct pullback for `Coeffs` along a map of diagrams of sites.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory
variable {K L : Type*} [Ring K] [Ring L]

namespace Cx.Hom
variable {A : Cx} {B : Cx} (u : A ⟶ₖ B) (hu : ∀ i, Function.Bijective (u.f i))

def binv (h : ∀ i, Function.Bijective (u.f i)) : B ⟶ₖ A where
  f i := (AddEquiv.ofBijective _ (h i)).symm.toAddMonoidHom
  comm {i j} e x := by
    let v k := AddEquiv.ofBijective _ (h k)
    apply (h j).1
    rw [← u.comm]
    change B.d e (v i ((v i).symm x)) = v j ((v j).symm (B.d e x))
    simp

@[simp] lemma binv_f_right (i) (x) : u.f i ((u.binv hu).f i x) = x :=
  (AddEquiv.ofBijective _ (hu i)).apply_symm_apply x

@[simp] lemma binv_f_left (i) (x) : (u.binv hu).f i (u.f i x) = x :=
  (AddEquiv.ofBijective _ (hu i)).symm_apply_apply x

@[simp] lemma comp_binv : u.comp (u.binv hu) = .id _ := by ext; simp
@[simp] lemma binv_comp : (u.binv hu).comp u = .id _ := by ext; simp

end Cx.Hom

section
variable {S : Site} {T : Site} {R : Site}

namespace CxSh

namespace Hom
variable {A : CxSh S} {B : CxSh S}
variable (u : A.Hom B) (hu : ∀ p i, Function.Bijective ((u.app p).f i))

/-- Inverse of a chain map of sheaf complexes, given bijectivity on stalks. -/
def binv (h : ∀ p i, Function.Bijective ((u.app p).f i)) : B.Hom A where
  app p := (u.app p).binv (h p)
  map i _ _ hs := (u.map i).reflect (fun p => (h p i).1) (by simpa)

@[simp] lemma binv_app (p) : (u.binv hu).app p = (u.app p).binv (hu p) := rfl
@[simp] lemma comp_binv : u.comp (u.binv hu) = .id _ := by ext p; simp
@[simp] lemma binv_comp : (u.binv hu).comp u = .id _ := by ext p; simp

end Hom

namespace Arrow

variable {A : CxSh S} {B : CxSh T} {C : CxSh R}
variable {u : A.Arrow B} {v w : B.Arrow C}

def IsPull (u : A.Arrow B) : Prop :=
  ∀ p i, Function.Bijective ((u.app p).f i)

@[simp] lemma isPull_id : (id A).IsPull := fun _ _ => Function.bijective_id

lemma IsPull.comp (hv : v.IsPull) (hu : u.IsPull) : (v.comp u).IsPull :=
  fun p i => (hv p i).comp (hu (v.base p) i)

lemma IsPull.of_comp (hu : u.IsPull) (h : (v.comp u).IsPull) : v.IsPull :=
  fun p i => ((hu (v.base p) i).of_comp_iff _).mp (h p i)

lemma app_heq_of_eq {u v : A.Arrow B} (h : u = v) (p) : HEq (u.app p) (v.app p) := by cases h; rfl

/-- Cancel a cartesian arrow to prove equality of arrows
(one must also prove agreement on bases). -/
lemma IsPull.cancel (hu : u.IsPull) (hb : v.base = w.base)
    (e : v.comp u = w.comp u) : v = w := by
  rcases v with ⟨g, a, ha⟩
  rcases w with ⟨g', b, hb'⟩
  obtain rfl : g = g' := hb
  have happ (p) : (a p).comp (u.app (g p)) = (b p).comp (u.app (g p)) :=
    eq_of_heq (app_heq_of_eq e p)
  refine ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i x => ?_)
  obtain ⟨y, rfl⟩ := (hu (g p) i).2 x
  exact congrArg (fun f => f.f i y) (happ p)

lemma IsPull.semilinear_of_comp [A.Scalar K] [B.Scalar K] [C.Scalar L] {σ : K →+* L}
    (hu : u.IsPull) (h : (v.comp u).Semilinear σ) (hl : u.Linear K) : v.Semilinear σ := by
  intro p i r x
  obtain ⟨y, rfl⟩ := (hu (v.base p) i).2 x
  rw [← hl]
  exact h p i r y

lemma IsPull.linear_of_comp [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hu : u.IsPull) (h : (v.comp u).Linear K) (hl : u.Linear K) : v.Linear K :=
  hu.semilinear_of_comp h.semi hl

namespace IsPull

lemma exists_factorHom (hu : u.IsPull) (k : A.Arrow C) (g : Geom R T)
    (hg : k.base = u.base.comp g) :
    ∃ v' : (g.pullCx B).Hom C, (ofHom g v').comp u = k := by
  rcases k with ⟨f, a, ha⟩
  change f = _ at hg
  subst f
  let lift : (g.pullCx (u.base.pullCx A)).Hom C := {
    app := a
    map i := by
      change (g.pullSheets (u.base.pullSheets (A.sheets i))).Map _ _
      rw [← Geom.pull_comp]
      exact ha i
  }
  refine ⟨lift.comp (g.pullCxHom (u.hom.binv hu)), ?_⟩
  refine ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i x => ?_)
  change (a p).f i (((u.app (g p)).binv (hu (g p))).f i ((u.app (g p)).f i x)) = _
  erw [Cx.Hom.binv_f_left]

variable (hu : u.IsPull) (k : A.Arrow C) (g : Geom R T)
    (hg : k.base = u.base.comp g)

def factorHom : (g.pullCx B).Hom C := (hu.exists_factorHom k g hg).choose

@[implicit_reducible]
def factor : B.Arrow C := ofHom g (hu.factorHom k g hg)

@[simp] lemma factor_base : (hu.factor k g hg).base = g := rfl

@[simp] lemma factor_comp : (hu.factor k g hg).comp u = k :=
  (hu.exists_factorHom k g hg).choose_spec

lemma isPull_factor (hk : k.IsPull) : (hu.factor k g hg).IsPull :=
  hu.of_comp (by simpa)

lemma factor_semilinear [A.Scalar K] [B.Scalar K] [C.Scalar L] {σ : K →+* L}
    (hl : u.Linear K) (hk : k.Semilinear σ) : (hu.factor k g hg).Semilinear σ :=
  hu.semilinear_of_comp (by simpa) hl

lemma factor_linear [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hl : u.Linear K) (hk : k.Linear K) : (hu.factor k g hg).Linear K :=
  hu.factor_semilinear k g hg hl hk.semi

end IsPull
end Arrow
end CxSh

namespace Geom

variable (f : Geom T S) (A : CxSh S)

@[implicit_reducible]
def pullCxArrow : A.Arrow (f.pullCx A) :=
  .ofHom f (.id _)

@[simp] lemma pullCxArrow_base : (f.pullCxArrow A).base = f := rfl
@[simp] lemma isPull_pullCxArrow : (f.pullCxArrow A).IsPull :=
  fun _ _ => Function.bijective_id

@[simp] lemma linear_pullCxArrow [A.Scalar K] : (f.pullCxArrow A).Linear K :=
  fun _ _ _ _ => rfl

end Geom
end

variable {J I : Type*} [Category* J] [Category* I]
variable {S : Sites J} {T : Sites J} {R : Sites J}

namespace Coeffs

section Vertical
variable {A : Coeffs S} {B : Coeffs S}

lemma Hom.arrow_injective : Function.Injective (arrow : A.Hom B → _) := by
  intro u v h
  apply Hom.ext
  intro i
  exact CxSh.Hom.arrow_injective (congrArg (fun w => w.app i) h)

/-- Build a Hom using naturality with total arrows. -/
def Hom.ofSquare (u : ∀ i, (A.obj i).Hom (B.obj i))
    (h : ∀ {i j} (f : i ⟶ j), (B.map f).comp (u j).arrow = (u i).arrow.comp (A.map f)) :
    A.Hom B where
  app := u
  commute f p := eq_of_heq (CxSh.Arrow.app_heq_of_eq (h f) p)

def Arrow.vertical (u : A.Arrow B) (h : u.base = .id _) : A.Hom B :=
  .ofSquare
    (fun i => (u.app i).vertical (congrArg (fun g => g.app i) h))
    (fun f => by erw [CxSh.Arrow.arrow_vertical, CxSh.Arrow.arrow_vertical, u.naturality])

@[simp] lemma Arrow.vertical_arrow (u : A.Arrow B) (h : u.base = .id _) :
    (u.vertical h).arrow = u := by
  ext i; exact CxSh.Arrow.arrow_vertical ..

end Vertical

namespace Arrow

variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs R}
variable {u : A.Arrow B} {v w : B.Arrow C}

def IsPull (u : A.Arrow B) : Prop := ∀ i, (u.app i).IsPull

@[simp] lemma isPull_id : (id A).IsPull := fun _ => CxSh.Arrow.isPull_id

lemma IsPull.pre (hu : u.IsPull) (F : I ⥤ J) : (u.pre F).IsPull :=
  fun i => hu (F.obj i)

lemma IsPull.comp (hv : v.IsPull) (hu : u.IsPull) : (v.comp u).IsPull :=
  fun i => (hv i).comp (hu i)

lemma IsPull.of_comp (hu : u.IsPull) (h : (v.comp u).IsPull) : v.IsPull :=
  fun i => (hu i).of_comp (h i)

lemma IsPull.cancel (hu : u.IsPull) (hb : v.base = w.base)
    (e : v.comp u = w.comp u) : v = w := by
  ext i
  exact (hu i).cancel (congrArg (fun g => g.app i) hb)
    (congrArg (fun k => k.app i) e)

lemma IsPull.semilinear_of_comp [A.Scalar K] [B.Scalar K] [C.Scalar L] {σ : K →+* L}
    (hu : u.IsPull) (h : (v.comp u).Semilinear σ) (hl : u.Linear K) : v.Semilinear σ :=
  fun i => (hu i).semilinear_of_comp (h i) (hl i)

lemma IsPull.linear_of_comp [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hu : u.IsPull) (h : (v.comp u).Linear K) (hl : u.Linear K) : v.Linear K :=
  hu.semilinear_of_comp h.semi hl

namespace IsPull
variable (hu : u.IsPull) (k : A.Arrow C) (g : R.Map T)
    (hg : k.base = u.base.comp g)

@[implicit_reducible]
def factor : B.Arrow C where
  app i := (hu i).factor (k.app i) (g.app i) (congrArg (fun s => s.app i) hg)
  naturality {i j} f := by
    apply (hu j).cancel
    · exact (g.naturality f).symm
    · erw [CxSh.Arrow.comp_assoc, CxSh.Arrow.IsPull.factor_comp,
          CxSh.Arrow.comp_assoc, u.naturality, ← CxSh.Arrow.comp_assoc,
          CxSh.Arrow.IsPull.factor_comp, k.naturality]

@[simp] lemma factor_base : (hu.factor k g hg).base = g := rfl

@[simp] lemma factor_comp : (hu.factor k g hg).comp u = k := by
  ext i; exact CxSh.Arrow.IsPull.factor_comp ..

lemma isPull_factor (hk : k.IsPull) : (hu.factor k g hg).IsPull :=
  hu.of_comp (by simpa)

lemma factor_semilinear [A.Scalar K] [B.Scalar K] [C.Scalar L] {σ : K →+* L}
    (hl : u.Linear K) (hk : k.Semilinear σ) : (hu.factor k g hg).Semilinear σ :=
  hu.semilinear_of_comp (by simpa) hl

lemma factor_linear [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hl : u.Linear K) (hk : k.Linear K) : (hu.factor k g hg).Linear K :=
  hu.factor_semilinear k g hg hl hk.semi

end IsPull
end Arrow

namespace Arrow.IsPull
variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs T}
variable {u : A.Arrow B} (hu : u.IsPull) (k : A.Arrow C)
  (hk : k.base = u.base)

lemma cancel_vertical {v w : B.Hom C} (hu : u.IsPull)
    (e : v.arrow.comp u = w.arrow.comp u) : v = w :=
  Hom.arrow_injective (hu.cancel rfl e)

/-- Factor across a cartesian arrow over the same map. -/
def descend : B.Hom C :=
  (hu.factor k (.id T) (by rw [Sites.Map.comp_id, hk])).vertical rfl

@[simp] lemma descend_comp : (hu.descend k hk).arrow.comp u = k := by
  erw [descend, vertical_arrow, factor_comp]

lemma descend_semilinear [A.Scalar K] [B.Scalar K] [C.Scalar L] {σ : K →+* L}
    (hl : u.Linear K) (hs : k.Semilinear σ) : (hu.descend k hk).Semilinear σ :=
  hu.semilinear_of_comp (v := (hu.descend k hk).arrow) (by simpa) hl

lemma descend_linear [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hl : u.Linear K) (hs : k.Linear K) : (hu.descend k hk).Linear K :=
  hu.descend_semilinear k hk hl hs.semi

lemma qiso_descend (hc : k.IsPull) : (hu.descend k hk).Qiso :=
  have h : (hu.descend k hk).arrow.IsPull := hu.of_comp (by simpa)
  fun i p => Cx.Hom.qiso_of_bijective _ (h i p)

end Arrow.IsPull
end Coeffs

namespace Sites.Map

variable (g : T.Map S) (A : Coeffs S)

open CxSh.Arrow (ofHom)

/-- Transition map for pulled-back coefficients. -/
def pullMove {i j} (f : i ⟶ j) :
    ((T.map f).pullCx ((g.app j).pullCx (A.obj j))).Hom ((g.app i).pullCx (A.obj i)) :=
  ((g.app j).isPull_pullCxArrow (A.obj j)).factorHom
    (((g.app i).pullCxArrow (A.obj i)).comp (A.map f)) (T.map f) (g.naturality f)

lemma pullMove_comp {i j} (f : i ⟶ j) :
    (ofHom _ (g.pullMove A f)).comp ((g.app j).pullCxArrow _) =
    ((g.app i).pullCxArrow _).comp (A.map f) :=
  ((g.app j).isPull_pullCxArrow _).factor_comp _ _ (g.naturality f)

/-- Pull back coefficients along a map of sites diagrams. -/
@[implicit_reducible]
def pullCoeffs : Coeffs T where
  obj i := (g.app i).pullCx (A.obj i)
  move := g.pullMove A
  move_id i := by
    apply ((g.app i).isPull_pullCxArrow _).cancel (T.map_id i)
    rw [pullMove_comp, A.map_id, CxSh.Arrow.id_comp, CxSh.Arrow.comp_id]
  move_comp {i j k} f h := by
    apply ((g.app k).isPull_pullCxArrow _).cancel (T.map_comp f h)
    rw [pullMove_comp, A.map_comp, CxSh.Arrow.comp_assoc, pullMove_comp,
      ← CxSh.Arrow.comp_assoc, ← CxSh.Arrow.comp_assoc, pullMove_comp]

lemma pullCoeffs_obj (i) : (g.pullCoeffs A).obj i = (g.app i).pullCx (A.obj i) := rfl

/-- Universal arrow to pulled-back coefficients. -/
@[implicit_reducible]
def pullArrow : A.Arrow (g.pullCoeffs A) where
  app i := (g.app i).pullCxArrow (A.obj i)
  naturality f := g.pullMove_comp A f

lemma pullArrow_app (i) : (g.pullArrow A).app i = (g.app i).pullCxArrow (A.obj i) := rfl

@[simp] lemma pullArrow_base : (g.pullArrow A).base = g := rfl
@[simp] lemma isPull_pullArrow : (g.pullArrow A).IsPull :=
  fun i => (g.app i).isPull_pullCxArrow (A.obj i)

instance [A.Scalar K] : (g.pullCoeffs A).Scalar K where
  scalar i := inferInstanceAs (((g.app i).pullCx (A.obj i)).Scalar K)
  linear {i j} f :=
    ((g.app j).isPull_pullCxArrow (A.obj j)).factor_linear
      (((g.app i).pullCxArrow (A.obj i)).comp (A.map f)) _ (g.naturality f)
      ((g.app j).linear_pullCxArrow _)
      (((g.app i).linear_pullCxArrow _).comp (A.linear_map f))

@[simp] lemma linear_pullArrow [A.Scalar K] : (g.pullArrow A).Linear K :=
  fun i => (g.app i).linear_pullCxArrow (A.obj i)

end Sites.Map

namespace Geom

lemma pullCxArrow_square {S : Site} {T : Site} (f : Geom T S)
    {A : CxSh S} {B : CxSh S} (u : A.Hom B) :
    (f.pullCxHom u).arrow.comp (f.pullCxArrow A) =
      (f.pullCxArrow B).comp u.arrow :=
  CxSh.Arrow.ext ((f.comp_id).trans (f.id_comp).symm) fun _ => .refl _

end Geom

namespace Coeffs

/-- Constant-pullback arrow is cartesian. -/
@[simp] lemma Arrow.isPull_const_id (f : T.Map S) (X : Cx) :
    (Arrow.const f (.id X)).IsPull := fun _ _ _ => Function.bijective_id

namespace Hom

variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S}

/-- Pull back a homomorphism. -/
@[implicit_reducible]
def pull (u : A.Hom B) (g : T.Map S) :
    (g.pullCoeffs A).Hom (g.pullCoeffs B) :=
  ofSquare (fun i => (g.app i).pullCxHom (u.app i)) (by
    intro i j f
    apply (g.isPull_pullArrow A j).cancel
    · exact ((T.map f).id_comp).trans ((T.map f).comp_id).symm
    · have e (i) :
          (((g.app i).pullCxHom (u.app i) :
            ((g.pullCoeffs A).obj i).Hom ((g.pullCoeffs B).obj i)).arrow).comp
              ((g.pullArrow A).app i) =
            ((g.pullArrow B).app i).comp (u.app i).arrow :=
          Geom.pullCxArrow_square ..
      rw [CxSh.Arrow.comp_assoc, e, ← CxSh.Arrow.comp_assoc, Arrow.naturality,
        CxSh.Arrow.comp_assoc, u.naturality]
      symm
      rw [CxSh.Arrow.comp_assoc, Arrow.naturality, ← CxSh.Arrow.comp_assoc,
        e, CxSh.Arrow.comp_assoc])

lemma pull_app (u : A.Hom B) (g : T.Map S) (i) :
    (u.pull g).app i = (g.app i).pullCxHom (u.app i) := rfl

lemma pull_square (u : A.Hom B) (g : T.Map S) :
    (u.pull g).arrow.comp (g.pullArrow A) = (g.pullArrow B).comp u.arrow := by
  ext i; exact Geom.pullCxArrow_square ..

@[simp] lemma pull_id (g : T.Map S) :
    (id A).pull g = id (g.pullCoeffs A) := rfl

lemma pull_comp (v : B.Hom C) (u : A.Hom B) (g : T.Map S) :
    (v.comp u).pull g = (v.pull g).comp (u.pull g) := rfl

variable {u : A.Hom B}

lemma Qiso.pull (h : u.Qiso) (g : T.Map S) : (u.pull g).Qiso :=
  fun i p => h i (g.app i p)

lemma Semilinear.pull [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    (h : u.Semilinear σ) (g : T.Map S) : (u.pull g).Semilinear σ :=
  fun i p => h i (g.app i p)

lemma Linear.pull [A.Scalar K] [B.Scalar K]
    (h : u.Linear K) (g : T.Map S) : (u.pull g).Linear K :=
  fun i p => h i (g.app i p)

end Hom
end Coeffs

end OAI.NumberTheory.Transcendence
