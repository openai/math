module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Affine
public import OAI.NumberTheory.Transcendence.Eff.QuotDefs

/-! # Presentations and postcomposition

A finite presentation of a map `R → S` frames Spec S over R.
It allows us to view a scheme over S as a scheme over R.

As with `AGFrame` generally, try to avoid different framings of definitionally
identical objects, e.g. if `v w : RingView φ` have different presentations,
then `v.spec` and `w.spec` are defeq but have different frames.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]

/-- A presentation of a ring extension by generators and relations. -/
structure RingView (φ : R →+* S) extends AP R where
  gen : Fin n → S
  solves : eqns.Solves φ gen
  lift_exists {A : Type} [CommRing A] (ρ : R →+* A) (a : Fin n → A) :
    eqns.Solves ρ a → ∃ ψ : S →+* A, ψ.comp φ = ρ ∧ ψ ∘ gen = a
  ext {A : Type} [CommRing A] ⦃f g : S →+* A⦄ :
    f.comp φ = g.comp φ → f ∘ gen = g ∘ gen → f = g

namespace RingView

variable {φ : R →+* S}

instance [ERep R] [ERep S] : ERep (RingView φ) :=
  ⟨fun v => getE v.toAP ∧ₑ getE v.gen⟩

variable (v : RingView φ)

lemma exists_hom_iff (ρ : R →+* A) (a : Fin v.n → A) :
    (∃ ψ : S →+* A, ψ.comp φ = ρ ∧ ψ ∘ v.gen = a) ↔ v.eqns.Solves ρ a := by
  refine ⟨?_, v.lift_exists _ _⟩
  rintro ⟨ψ, rfl, rfl⟩
  exact v.solves.map ψ

section
variable (ρ : R →+* A) (a : Fin v.n → A) (ha : v.eqns.Solves ρ a)

def lift : v.eqns.Solves ρ a → (S →+* A) :=
  fun h => (v.lift_exists ρ a h).choose

@[simp] lemma lift_comp : (v.lift ρ a ha).comp φ = ρ :=
  (v.lift_exists ρ a ha).choose_spec.1

@[simp] lemma lift_gen : v.lift ρ a ha ∘ v.gen = a :=
  (v.lift_exists ρ a ha).choose_spec.2

end

/-- The ring viewed as a quotient of a polynomial ring. -/
def iso : v.eqns.Ring ≃+* S :=
  RingEquiv.ofRingHom (v.eqns.lift φ v.gen v.solves) (v.lift _ _ v.eqns.solves)
    (by
      apply v.ext
      · simp [RingHom.comp_assoc]
      · rw [RingHom.coe_comp, Function.comp_assoc, lift_gen]
        ext; simp)
    (by
      apply v.eqns.hom_ext
      · simp [RingHom.comp_assoc]
      · funext i
        simp only [Function.comp_apply, RingHom.comp_apply, Eqns.lift_gen]
        exact congrFun (v.lift_gen ..) i)

@[simp] lemma iso_base : v.iso.toRingHom.comp v.eqns.base = φ :=
  v.eqns.lift_comp_base _ _ v.solves

@[simp] lemma iso_gen (i) : v.iso (v.eqns.gen i) = v.gen i :=
  v.eqns.lift_gen _ _ v.solves i

lemma exists_poly (s : S) :
    ∃ p : MvPolynomial (Fin v.n) R, MvPolynomial.eval₂ φ v.gen p = s := by
  obtain ⟨x, rfl⟩ := v.iso.surjective s
  obtain ⟨p, rfl⟩ := v.eqns.quot_surjective x
  exact ⟨p, (v.eqns.lift_quot _ _ v.solves p).symm⟩

include v in
lemma finiteType : φ.FiniteType := by
  rw [← v.iso_base]
  exact (RingHom.FiniteType.of_surjective _ v.iso.surjective).comp
    ((spMap_isSFT_iff _).mp v.toAP.obj.sft)

include v in
lemma sft : IsSFT (Sp.map φ) := (spMap_isSFT_iff _).mpr v.finiteType

/-! ## The spectrum -/

/-- Spectrum of the extension (compare with the spectrum of the presentation,
`v.toAP.obj`). -/
@[implicit_reducible] def spec : SchFT R where
  X := Sp S
  π := Sp.map φ
  sft := v.sft

lemma spec_X : v.spec.X = Sp S := rfl
lemma spec_π : v.spec.π = Sp.map φ := rfl

instance : IsAffine v.spec.X :=
  inferInstanceAs (IsAffine (Sp _))

instance frameSpec : AGFrame v.spec where
  arity := v.n
  names _ _ _ a x := a = x.toRingHom ∘ v.gen
  unique := by
    intro _ _ _ a x y h hx hy
    simp only [spec_π, Sp.map_pt] at h
    apply Sp.ptEquiv.injective
    exact v.ext (Sp.ptEquiv.symm.injective h) (hx.symm.trans hy)
  exists_name _ _ _ _ := ⟨_, rfl⟩
  definable _ _ _ x := (PP.Definable.vars_eq_const (x.toRingHom ∘ v.gen)).congr
    (fun _ _ _ _ _ => by rw [Sp.toRingHom_map]; rfl)

open AGFrame

lemma names_spec [IsLocalRing A] (a) (x : v.spec.X.pt A) :
    names a x ↔ a = x.toRingHom ∘ v.gen :=
  Iff.rfl

/-! ## Postcomposition -/

@[implicit_reducible] def post (X : SchFT S) : SchFT R :=
  letI := v.sft
  X.post (Sp.map φ)

lemma post_X (X : SchFT S) : (v.post X).X = X.X := rfl
lemma post_π (X : SchFT S) : (v.post X).π = X.π ≫ Sp.map φ := rfl

/-- The structure map over R. -/
def postπ (X : SchFT S) : v.post X ⟶ v.spec :=
  ⟨X.π, rfl⟩

def postHom {X Y : SchFT S} (f : X ⟶ Y) : v.post X ⟶ v.post Y :=
  letI := v.sft
  f.post (Sp.map φ)

@[simps obj map] def postFunctor : SchFT S ⥤ SchFT R where
  obj := v.post
  map := v.postHom
  map_id _ := rfl
  map_comp _ _ := rfl

section
variable (X : SchFT S) [AGFrame X]

instance framePost : AGFrame (v.post X) where
  arity := v.n + arity X
  names _ _ _ a x :=
    names (a ∘ Fin.castAdd _) ((v.postπ X).hom.pt x) ∧
    names (X := X) (a ∘ Fin.natAdd _) x
  unique := by
    intro _ _ _ a x y h hx hy
    have he := AGFrame.unique (by simpa) hx.1 hy.1
    exact AGFrame.unique (X := X) he hx.2 hy.2
  exists_name _ _ _ x := by
    obtain ⟨a, h⟩ := AGFrame.exists_name ((v.postπ X).hom.pt x)
    obtain ⟨b, g⟩ := AGFrame.exists_name (X := X) x
    refine ⟨Fin.append a b, ?_⟩
    rw [PP.append_comp_left, PP.append_comp_right]
    exact ⟨h, g⟩
  definable _ _ _ x := by
    simp only [Scheme.pt.pt_map]
    exact ((AGFrame.definable _).reindex _).and
      ((AGFrame.definable (X := X) x).reindex _)

instance : AGFrame (v.postFunctor.obj X) := framePost v X

lemma names_post [IsLocalRing A] (a) (x : (v.post X).X.pt A) :
    names a x ↔ a ∘ Fin.castAdd _ = (X.π.pt x).toRingHom ∘ v.gen ∧
      names (X := X) (a ∘ Fin.natAdd _) x :=
  Iff.rfl

end

/-! ## Examples -/

/-- The tautological presentation. -/
def taut (P : AP R) : RingView P.eqns.base where
  toAP := P
  gen := P.eqns.gen
  solves := P.eqns.solves
  lift_exists ρ a := (P.eqns.exists_hom_iff ρ a).mpr
  ext := P.eqns.hom_ext

open Polynomial in
/-- Polynomial ring. -/
def poly (R : Type) [CommRing R] : RingView (C (R := R)) where
  n := 1
  eqns := ⟨[]⟩
  gen _ := X
  solves := AP.space_solves (m := 1) _ _
  lift_exists ρ a _ :=
    ⟨eval₂RingHom ρ (a 0), by ext; simp, funext fun i => by
      fin_cases i; exact eval₂_X ..⟩
  ext h g := by
    ext
    · exact DFunLike.congr_fun h _
    · exact congrFun g 0

/-- The standard line. -/
abbrev line (R : Type) [CommRing R] : SchFT R :=
  (poly R).spec

/-! ### Localization -/

open IsLocalization.Away MvPolynomial in
def ofAway (x : R) (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away x S] :
    RingView (algebraMap R S) where
  n := 1
  eqns := ⟨[C x * X 0 - 1]⟩
  gen _ := invSelf x
  solves := by simp [Eqns.Solves, eval₂_sub]
  ext h _ := IsLocalization.ringHom_ext (Submonoid.powers x) h
  lift_exists ρ a h := by
    have he : ρ x * a 0 = 1 := by simpa [Eqns.Solves, eval₂_sub, sub_eq_zero] using h
    have hu : IsUnit (ρ x) := isUnit_iff_exists_inv.mpr ⟨_, he⟩
    refine ⟨IsLocalization.Away.lift x hu, RingHom.ext (lift_eq x hu), funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    apply hu.mul_right_inj.mp
    rw [he, ← lift_eq (S := S) x hu x]
    dsimp only [Function.comp_apply]
    rw [← map_mul, mul_invSelf, map_one]

/-- Localization away from an element. -/
def away (x : R) : RingView (algebraMap R (Localization.Away x)) :=
  ofAway x _

end RingView

end OAI.NumberTheory.Transcendence.Effective
