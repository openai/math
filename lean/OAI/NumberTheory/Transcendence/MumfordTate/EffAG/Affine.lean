module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Rep

/-! # Equations, affine schemes and coordinates

`Eqns R ι` is a list of equations over `R`, with coordinate ring `.Ring`.
`AP R` is a finite affine presentation with eqns in `n` variables. It gives
a framed `SchFT R` with the expected universal property on points.

We also give ways to frame a scheme via a set of coordinates, and a
representation of points.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

variable {R ι A B : Type} [CommRing R] [CommRing A] [CommRing B]

/-- Data of a point over a given base point. -/
instance repFiberPt [ERep A] (X : SchFT R) [AGFrame X] (s : (Sp R).pt A) :
    ERep {x : (no_index X.X).pt A // no_index (X.π.pt x = s)} := ⟨fun x => ptData X x.val⟩


open MvPolynomial

/-- A system of equations. -/
structure Eqns (R ι : Type) [CommRing R] where
  rels : List (MvPolynomial ι R)

namespace Eqns

instance [ERep R] [ERep ι] : ERep (Eqns R ι) := .via rels

variable (E : Eqns R ι)

def ideal : Ideal (MvPolynomial ι R) :=
  Ideal.span {p | p ∈ E.rels}

/-- The quotient algebra. -/
abbrev Ring := MvPolynomial ι R ⧸ E.ideal

def quot : MvPolynomial ι R →+* E.Ring := Ideal.Quotient.mk _

def base : R →+* E.Ring := E.quot.comp C

lemma base_eq_algebraMap : E.base = algebraMap R E.Ring := rfl

def gen (i : ι) : E.Ring := E.quot (X i)

def Solves (ρ : R →+* A) (x : ι → A) : Prop :=
  ∀ p ∈ E.rels, eval₂ ρ x p = 0

lemma solves_iff (ρ : R →+* A) (x : ι → A) :
    E.Solves ρ x ↔ E.ideal ≤ RingHom.ker (eval₂Hom ρ x) := by rw [ideal, Ideal.span_le]; rfl

lemma quot_surjective : Function.Surjective E.quot :=
  Ideal.Quotient.mk_surjective

@[simp] lemma eval₂Hom_gen : eval₂Hom E.base E.gen = E.quot := by
  ext <;> simp <;> rfl

lemma solves : E.Solves E.base E.gen := by
  rw [solves_iff, eval₂Hom_gen]
  exact fun _ => Ideal.Quotient.eq_zero_iff_mem.mpr

variable {E} in
lemma Solves.map {ρ : R →+* A} {x : ι → A} (h : E.Solves ρ x) (f : A →+* B) :
    E.Solves (f.comp ρ) (f ∘ x) := by
  intro p hp
  rw [← eval₂_comp_left, h p hp, map_zero]

variable (ρ : R →+* A) (x : ι → A)

/-- A solution gives a ring homomorphism. -/
def lift (h : E.Solves ρ x) : E.Ring →+* A :=
  Ideal.Quotient.lift _ (eval₂Hom ρ x) (fun _ hp => (E.solves_iff _ _).mp h hp)

variable (h : E.Solves ρ x)

@[simp] lemma lift_quot (p) : E.lift ρ x h (E.quot p) = eval₂ ρ x p :=
  Ideal.Quotient.lift_mk _ _ _

@[simp] lemma lift_base (r) : E.lift ρ x h (E.base r) = ρ r := by
  simp [base]

@[simp] lemma lift_comp_base : (E.lift ρ x h).comp E.base = ρ :=
  RingHom.ext (E.lift_base ρ x h)

@[simp] lemma lift_gen (i) : E.lift ρ x h (E.gen i) = x i := by
  simp [gen]

lemma map_quot (f : E.Ring →+* A) (p) :
    f (E.quot p) = eval₂ (f.comp E.base) (f ∘ E.gen) p := by
  rw [← eval₂_comp_left]
  change _ = f (eval₂Hom _ _ p)
  rw [eval₂Hom_gen]

lemma hom_ext {f g : E.Ring →+* A} (h : f.comp E.base = g.comp E.base)
    (hg : f ∘ E.gen = g ∘ E.gen) : f = g := by
  apply RingHom.ext
  intro a
  obtain ⟨p, rfl⟩ := E.quot_surjective a
  rw [map_quot, map_quot, h, hg]

lemma exists_hom_iff :
    (∃ f : E.Ring →+* A, f.comp E.base = ρ ∧ f ∘ E.gen = x) ↔ E.Solves ρ x :=
  ⟨by rintro ⟨f, rfl, rfl⟩; exact E.solves.map f,
   fun h => ⟨_, E.lift_comp_base _ _ h, funext (E.lift_gen _ _ h)⟩⟩

end Eqns


lemma spMap_isSFT_iff (ρ : R →+* A) :
    IsSFT (Sp.map ρ) ↔ ρ.FiniteType := by
  have : LocallyOfFiniteType (Sp.map ρ) ↔ ρ.FiniteType :=
    HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
  rw [← this]
  exact ⟨fun _ => inferInstance, fun _ => {}⟩

/-! ## Framing via coordinates -/

variable {m : ℕ}

namespace AGFrame

section
variable (Z : SchFT R) (g : Fin m → Z.X.Raw)

/-- The regular functions `g` distinguish points in each fiber. -/
def IsCoordinates : Prop :=
  (∀ i, Z.X.RegOn Set.univ (g i)) ∧
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (x y : Z.X.pt A),
    Z.π.pt x = Z.π.pt y → x.eval ∘ g = y.eval ∘ g → x = y

lemma eval_after_map_exists {Y : Scheme.{0}} (x : Y.pt A) (f : Y.Raw)
    (hf : Y.RegOn Set.univ f) :
    ∃ a : A, ∀ ⦃B : Type⦄ [CommRing B] [IsLocalRing B] (φ : A →+* B),
      (x.map φ).eval f = φ a := by
  obtain ⟨a, h⟩ := Sp.exists_raw _ (hf.map x.hom)
  refine ⟨a, fun _ _ _ φ => ?_⟩
  rw [← Scheme.pt.pt_hom, Scheme.pt.eval_pt, ← h, Sp.eval_raw, Sp.toRingHom_pt]

/-- Frame a scheme by coordinates. -/
@[implicit_reducible] def ofCoordinates (h : IsCoordinates Z g) : AGFrame Z where
  arity := m
  names _ _ _ a x := a = x.eval ∘ g
  unique _ _ _ _ _ _ h₁ h₂ h₃ := h.2 _ _ h₁ (h₂.symm.trans h₃)
  exists_name _ _ _ _ := ⟨_, rfl⟩
  definable A _ _ x := by
    choose a ha using fun i => eval_after_map_exists x (g i) (h.1 i)
    refine (PP.Definable.vars_eq_const a).congr fun _ _ _ φ b => ?_
    rw [show (x.map φ).eval ∘ g = φ ∘ a from funext fun i => ha i φ]

end

end AGFrame

/-! ## Affine schemes -/

/-- Finite affine presentation over the ring `R`. -/
structure AP (R : Type) [CommRing R] where
  n : ℕ
  eqns : Eqns R (Fin n)

namespace AP

instance [ERep R] : ERep (AP R) :=
  ⟨fun P => getE P.n ∧ₑ getE P.eqns⟩

variable (P : AP R)

/-- The scheme of solutions. -/
@[implicit_reducible] def obj : SchFT R where
  X := Sp P.eqns.Ring
  π := Sp.map P.eqns.base
  sft := (spMap_isSFT_iff _).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType R P.eqns.Ring))

lemma obj_X : P.obj.X = Sp P.eqns.Ring := rfl
lemma obj_π : P.obj.π = Sp.map P.eqns.base := rfl

instance : IsAffine P.obj.X :=
  inferInstanceAs (IsAffine (Sp _))

def coord (i : Fin P.n) : P.obj.X.Raw := Sp.raw (P.eqns.gen i)

lemma regOn_coord (i : Fin P.n) :
    P.obj.X.RegOn Set.univ (P.coord i) :=
  fun x _ => Sp.regAt_raw _ x

def hom (x : P.obj.X.pt A) : P.eqns.Ring →+* A :=
  x.toRingHom

lemma hom_base (x : P.obj.X.pt A) :
    (P.hom x).comp P.eqns.base = (P.obj.π.pt x).toRingHom := by
  rw [obj_π, Sp.map_pt, Sp.toRingHom_pt]
  rfl

/-- Coordinates of a point. -/
def atPt (x : P.obj.X.pt A) : Fin P.n → A :=
  P.hom x ∘ P.eqns.gen

@[simp] lemma atPt_map (x : P.obj.X.pt A) (φ : A →+* B) :
    P.atPt (x.map φ) = φ ∘ P.atPt x := by
  unfold atPt hom
  rw [Sp.toRingHom_map]
  rfl

@[simp] lemma eval_coord [IsLocalRing A] (x : P.obj.X.pt A) (i) :
    x.eval (P.coord i) = P.atPt x i :=
  Sp.eval_raw x _

lemma pt_ext {x y : P.obj.X.pt A} (hb : P.obj.π.pt x = P.obj.π.pt y)
    (he : P.atPt x = P.atPt y) : x = y := by
  have : P.hom x = P.hom y := P.eqns.hom_ext (by rw [hom_base, hom_base, hb]) he
  exact Sp.ptEquiv.injective this

lemma atPt_solves (x : P.obj.X.pt A) :
    P.eqns.Solves (P.obj.π.pt x).toRingHom (P.atPt x) := by
  rw [← hom_base]
  exact P.eqns.solves.map _

lemma exists_pt_iff (ρ : R →+* A) (a : Fin P.n → A) :
    (∃ x, P.obj.π.pt x = Sp.pt ρ ∧ P.atPt x = a) ↔ P.eqns.Solves ρ a := by
  constructor
  · rintro ⟨x, h, rfl⟩
    simpa only [h, Sp.toRingHom_pt] using P.atPt_solves x
  · rw [← Eqns.exists_hom_iff]
    rintro ⟨f, h, rfl⟩
    refine ⟨Sp.pt f, ?_, ?_⟩ <;> simp [obj_π, atPt, hom, h]

instance frame : AGFrame P.obj where
  arity := P.n
  names _ _ _ a x := a = P.atPt x
  unique _ _ _ _ _ _ hb hx hy := P.pt_ext hb (hx.symm.trans hy)
  exists_name _ _ _ _ := ⟨_, rfl⟩
  definable _ _ _ x := (PP.Definable.vars_eq_const (P.atPt x)).congr
    fun _ _ _ _ _ => by rw [atPt_map]

lemma names_iff [IsLocalRing A] (a) (x : P.obj.X.pt A) :
    AGFrame.names a x ↔ a = P.atPt x :=
  Iff.rfl

/-- Affine space presented without equations. -/
def space (R : Type) [CommRing R] (n : ℕ) : AP R := ⟨n, ⟨[]⟩⟩

lemma space_solves (ρ : R →+* A) (a : Fin m → A) :
    (space R m).eqns.Solves ρ a := by intro p hp; cases hp

/-- Any finitely presented algebra has a finite affine presentation. -/
lemma exists_algEquiv (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] :
    ∃ P : AP R, Nonempty (P.eqns.Ring ≃ₐ[R] A) := by
  obtain ⟨n, f, hf, s, hs⟩ := Algebra.FinitePresentation.out (R := R) (A := A)
  let P : AP R := ⟨n, ⟨s.toList⟩⟩
  have h : P.eqns.ideal = RingHom.ker f := by
    change Ideal.span {p | p ∈ s.toList} = _
    rw [show {p | p ∈ s.toList} = (s : Set _) by ext; simp]
    exact hs
  exact ⟨P, ⟨(Ideal.quotientEquivAlgOfEq R h).trans (Ideal.quotientKerAlgEquivOfSurjective hf)⟩⟩

variable [IsNoetherianRing R]

private def spIso (e : A ≃+* B) : Sp B ≅ Sp A where
  hom := Sp.map e.toRingHom
  inv := Sp.map e.symm.toRingHom
  hom_inv_id := by
    rw [← Sp.map_comp, ← Sp.map_id]
    congr 1
    ext; exact e.apply_symm_apply _
  inv_hom_id := by
    rw [← Sp.map_comp, ← Sp.map_id]
    congr 1
    ext; exact e.symm_apply_apply _

private lemma exists_iso_of_sp (X : SchFT R) (h : X.X ≅ Sp A) :
    ∃ P : AP R, Nonempty (X ≅ P.obj) := by
  let ρ := Sp.pre (h.inv ≫ X.π)
  have hρ : Sp.map ρ = h.inv ≫ X.π := Sp.map_pre _
  let := ρ.toAlgebra
  have : Algebra.FiniteType R A := by
    rw [← RingHom.finiteType_algebraMap]
    change ρ.FiniteType
    rw [← spMap_isSFT_iff, hρ]
    have : IsSFT h.inv := {}
    infer_instance
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp this
  obtain ⟨P, ⟨e⟩⟩ := exists_algEquiv R A
  refine ⟨P, ⟨SFT.isoMk (h ≪≫ spIso e.toRingEquiv) ?_⟩⟩
  change (h.hom ≫ Sp.map e.toRingEquiv.toRingHom) ≫ Sp.map P.eqns.base = _
  have : e.toRingEquiv.toRingHom.comp P.eqns.base = ρ := RingHom.ext e.commutes
  rw [Category.assoc, ← Sp.map_comp, this, hρ, h.hom_inv_id_assoc]

lemma exists_iso (X : SchFT R) [IsAffine X.X] :
    ∃ P : AP R, Nonempty (X ≅ P.obj) :=
  exists_iso_of_sp X X.X.isoSpec

lemma isAffine_iff (X : SchFT R) :
    IsAffine X.X ↔ ∃ P : AP R, Nonempty (X ≅ P.obj) := by
  refine ⟨fun _ => exists_iso X, ?_⟩
  rintro ⟨P, ⟨e⟩⟩
  exact IsAffine.of_isIso e.hom.hom

end AP

/-- An affine chart with explicit equations. -/
structure AGChart (X : SchFT R) where
  P : AP R
  f : P.obj ⟶ X
  [immersion : IsOpenImmersion f.hom]

attribute [instance] AGChart.immersion

def AGChart.U {X : SchFT R} (c : AGChart X) : X.X.Opens :=
  c.f.hom.opensRange

/-- A finite affine atlas. -/
structure AGAtlas (X : SchFT R) where
  n : ℕ
  chart : Fin n → AGChart X
  cover (x : X.X) : ∃ i, x ∈ (chart i).U

variable {X : SchFT R}

instance [ERep R] [AGFrame X] : ERep (AGChart X) :=
  ⟨fun c => getE c.P ∧ₑ getE c.f⟩

instance [ERep R] [AGFrame X] : ERep (AGAtlas X) :=
  ⟨fun a => getE a.n ∧ₑ getE a.chart⟩

lemma AGAtlas.cover_pt (a : AGAtlas X) [IsLocalRing A] (x : X.X.pt A) :
    ∃ i, x ∈ Set.range (a.chart i).f.hom.pt := by
  obtain ⟨i, h⟩ := a.cover x.support
  exact ⟨i, (Scheme.pt.mem_range_pt_iff ..).mpr h⟩

variable [IsNoetherianRing R]

lemma AGChart.exists_of_affine {U : X.X.Opens} (h : IsAffineOpen U) :
    ∃ c : AGChart X, c.U = U := by
  have : IsAffine (X.openSub U).X := h
  obtain ⟨P, ⟨e⟩⟩ := AP.exists_iso (X.openSub U)
  let c : AGChart X :=
    { P := P, f := e.inv ≫ X.openImm U
      immersion := by rw [SFT.comp_hom]; infer_instance }
  refine ⟨c, SetLike.coe_injective ?_⟩
  change Set.range (U.ι ∘ e.inv.hom) = _
  rw [Set.range_comp, e.inv.hom.surjective.range_eq, Set.image_univ, U.range_ι]

lemma AGChart.exists_small {x : X.X} {U : X.X.Opens} (hx : x ∈ U) :
    ∃ c : AGChart X, x ∈ c.U ∧ c.U ≤ U := by
  obtain ⟨V, hV, hx, hle⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨c, rfl⟩ := AGChart.exists_of_affine hV
  exact ⟨c, hx, hle⟩

instance : Nonempty (AGAtlas X) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun c : AGChart X => (c.U : Set X.X)) (fun c => c.U.isOpen) (by
      intro x _
      obtain ⟨c, h, _⟩ := AGChart.exists_small (show x ∈ (⊤ : X.X.Opens) from trivial)
      exact Set.mem_iUnion.mpr ⟨c, h⟩)
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin ↥s
  refine ⟨⟨n, fun i => (f.symm i).val, fun x => ?_⟩⟩
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨h, hc⟩ := Set.mem_iUnion.mp hc
  exact ⟨f ⟨c, h⟩, by simpa using hc⟩

end OAI.NumberTheory.Transcendence.Effective
