module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Affine
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Test.EtaleNeighborhood

/-!
# Affine tests

Detection (`effective-specialization-and-period-relations-at-finite-places`),
`boundary:test`.

`Test R p` is an affine test, with the underlying scheme given by
a finite presentation. We use explicit affine coordinates for J.
The special-fiber condition is phrased as `IsNeighborhood`: étale
and an isomorphism mod p. See `Neighborhood` for equivalence in the
usual cases (e.g. R valuation ring of a mixed-characteristic rank-one
field).

`Test.shape R m n` gives a presentation of J^m × G_m^n.
The standard object `Test.standard R r` has (m,n)=(r,r).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

open AlgebraicGeometry CategoryTheory Effective

namespace Test

abbrev arity (m n : ℕ) := m * 3 + n * 2

def indices (m n : ℕ) :
    ((Fin m × Fin 3) ⊕ (Fin n × Fin 2)) ≃ Fin (arity m n) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

open MvPolynomial

variable (R : Type) [CommRing R]

def jRel (m n : ℕ) (i : Fin m) : MvPolynomial (Fin (arity m n)) R :=
  let a := X (indices m n (.inl (i, 0)))
  let b := X (indices m n (.inl (i, 1)))
  let t := X (indices m n (.inl (i, 2)))
  a * b - t * (1 - t)

def gRel (m n : ℕ) (i : Fin n) : MvPolynomial (Fin (arity m n)) R :=
  X (indices m n (.inr (i, 0))) * X (indices m n (.inr (i, 1))) - 1

/-- J^m × G_m^n. -/
def shape (m n : ℕ) : AP R :=
  ⟨_, ⟨List.ofFn (jRel R m n) ++ List.ofFn (gRel R m n)⟩⟩

abbrev J : AP R := shape R 1 0
abbrev standard (r : ℕ) : AP R := shape R r r

end Test

/-- An affine test, with a chosen presentation for its source. -/
structure Test (R : Type) [CommRing R] (p : ℕ) where
  r : ℕ
  src : AP R
  f : src.obj ⟶ (Test.standard R r).obj
  nhd : IsNeighborhood p f.hom

namespace Test

variable {R : Type} [CommRing R] {p : ℕ} (U : Test R p)

abbrev d := 3 * U.r

instance etale : Etale U.f.hom := U.nhd.etale

instance [ERep R] : ERep (Test R p) :=
  ⟨fun V => getE V.r ∧ₑ getE V.src ∧ₑ getE V.f⟩

/-- The trivial test. -/
abbrev std (R : Type) [CommRing R] (p r : ℕ) : Test R p where
  r := r
  src := standard R r
  f := 𝟙 _
  nhd := IsNeighborhood.of_isIso _ _

/-- Fiber, e.g. the generic fiber. -/
abbrev fiber {S : Type} [CommRing S] (ρ : R →+* S) : SchFT S :=
  U.src.obj.baseChange (Sp.map ρ)

/-! ## Points of the standard object -/

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {m n : ℕ}

/--
Point of J = pair of complementary lines.
Coordinates in terms of the projector onto the first line
with second line as kernel: matrix [[t,a],[b,1-t]].
-/
@[ext]
structure JPt (A : Type) [CommRing A] where
  a : A
  b : A
  t : A
  ab : a * b = t * (1 - t)

namespace JPt

/-- (0,∞). -/
def base (A : Type) [CommRing A] : JPt A :=
  ⟨0, 0, 0, by simp⟩

def map (f : A →+* B) (x : JPt A) : JPt B :=
  ⟨f x.a, f x.b, f x.t, by rw [← map_mul, x.ab, map_mul, map_sub, map_one]⟩

@[simp] lemma map_id (x : JPt A) : x.map (.id A) = x := rfl

lemma map_comp (f : A →+* B) (g : B →+* C) (x : JPt A) :
    x.map (g.comp f) = (x.map f).map g := rfl

@[simp] lemma map_base (f : A →+* B) : (base A).map f = base B := by simp [map, base]

end JPt

@[ext]
structure ShapePt (m n : ℕ) (A : Type) [CommRing A] where
  j : Fin m → JPt A
  u : Fin n → Aˣ

namespace ShapePt

def base (m n : ℕ) (A : Type) [CommRing A] : ShapePt m n A :=
  ⟨fun _ => JPt.base A, fun _ => 1⟩

def map (f : A →+* B) (x : ShapePt m n A) : ShapePt m n B :=
  ⟨fun i => (x.j i).map f, fun i => Units.map f.toMonoidHom (x.u i)⟩

variable (x : ShapePt m n A)

@[simp] lemma map_id : x.map (.id A) = x := rfl

lemma map_comp (f : A →+* B) (g : B →+* C) :
    x.map (g.comp f) = (x.map f).map g := rfl

@[simp] lemma map_base (f : A →+* B) : (base m n A).map f = base m n B := by simp [map, base]

def coords : Fin (arity m n) → A :=
  (Sum.elim
    (fun i => ![(x.j i.1).a, (x.j i.1).b, (x.j i.1).t] i.2)
    (fun i => ![(x.u i.1 : A), ((x.u i.1)⁻¹ : Aˣ) ] i.2)) ∘
  (indices m n).symm

lemma coords_j (i : Fin m) (k : Fin 3) :
    x.coords (indices m n (.inl (i, k))) = ![(x.j i).a, (x.j i).b, (x.j i).t] k := by
  simp [coords]

lemma coords_u (i : Fin n) (k : Fin 2) :
    x.coords (indices m n (.inr (i, k))) = ![(x.u i : A), ((x.u i)⁻¹ : Aˣ)] k := by
  simp [coords]

lemma coords_map (f : A →+* B) : (x.map f).coords = f ∘ x.coords := by
  funext i
  obtain ⟨⟨j, k⟩|⟨j, k⟩, rfl⟩ := (indices m n).surjective i
  · rw [coords_j, Function.comp_apply, coords_j]
    fin_cases k <;> rfl
  · rw [coords_u, Function.comp_apply, coords_u]
    fin_cases k <;> rfl

lemma coords_injective : Function.Injective (coords : ShapePt m n A → _) := by
  intro x y h
  have j (i : Fin m) (k : Fin 3) := congrFun h (indices m n (.inl (i, k)))
  simp only [coords_j] at j
  refine ShapePt.ext (funext fun i => JPt.ext (j i 0) (j i 1) (j i 2)) ?_
  funext i
  have u := congrFun h (indices m n (.inr (i, 0)))
  rw [coords_u, coords_u] at u
  exact Units.ext u

lemma solves (ρ : R →+* A) : (shape R m n).eqns.Solves ρ x.coords := by
  unfold Eqns.Solves shape
  dsimp
  intro P hP
  simp only [List.mem_append, List.mem_ofFn] at hP
  rcases hP with ⟨i, rfl⟩|⟨i, rfl⟩
  · simp [jRel, coords_j, JPt.ab]
  · simp [gRel, coords_u]

end ShapePt

variable (R m n)

abbrev ShapeRing := (shape R m n).eqns.Ring

abbrev shapeBase : R →+* ShapeRing R m n := (shape R m n).eqns.base

abbrev gen : Fin (arity m n) → ShapeRing R m n := (shape R m n).eqns.gen

/-- Universal point in the coordinate ring. -/
def univPt : ShapePt m n (ShapeRing R m n) where
  j i :=
    ⟨gen R m n (indices m n (.inl (i, 0))),
     gen R m n (indices m n (.inl (i, 1))),
     gen R m n (indices m n (.inl (i, 2))), by
      have h := (shape R m n).eqns.solves (jRel R m n i)
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      change MvPolynomial.eval₂ (shapeBase R m n) (gen R m n) _ = 0 at h
      simpa [jRel, sub_eq_zero] using h⟩
  u i := Units.mkOfMulEqOne
    (gen R m n (indices m n (.inr (i, 0))))
    (gen R m n (indices m n (.inr (i, 1)))) (by
      have h := (shape R m n).eqns.solves (gRel R m n i)
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      change MvPolynomial.eval₂ (shapeBase R m n) (gen R m n) _ = 0 at h
      simpa [gRel, sub_eq_zero] using h)

lemma coords_univPt : (univPt R m n).coords = gen R m n := by
  funext i
  obtain ⟨⟨j, k⟩|⟨j, k⟩, rfl⟩ := (indices m n).surjective i
  · rw [ShapePt.coords_j]
    fin_cases k <;> rfl
  · rw [ShapePt.coords_u]
    fin_cases k <;> rfl

variable {R m n}

/-- Evaluation. -/
def ShapePt.lift (x : ShapePt m n A) (ρ : R →+* A) : ShapeRing R m n →+* A :=
  (shape R m n).eqns.lift ρ x.coords (x.solves ρ)

@[simp] lemma lift_comp_base (ρ : R →+* A) (x : ShapePt m n A) :
    (x.lift ρ).comp (shapeBase R m n) = ρ :=
  Eqns.lift_comp_base ..

@[simp] lemma map_lift (ρ : R →+* A) (x : ShapePt m n A) :
    (univPt R m n).map (x.lift ρ) = x := by
  apply ShapePt.coords_injective
  rw [ShapePt.coords_map, coords_univPt]
  exact funext fun i => Eqns.lift_gen ..

lemma ring_ext {f g : ShapeRing R m n →+* A} (hb : f.comp (shapeBase R m n) = g.comp (shapeBase R m n))
    (hx : (univPt R m n).map f = (univPt R m n).map g) : f = g := by
  refine Eqns.hom_ext _ hb ?_
  have h := congrArg ShapePt.coords hx
  rwa [ShapePt.coords_map, ShapePt.coords_map, coords_univPt] at h

def read (x : (shape R m n).obj.X.pt A) : ShapePt m n A :=
  (univPt R m n).map ((shape R m n).hom x)

lemma coords_read (x : (shape R m n).obj.X.pt A) :
    (read x).coords = (shape R m n).atPt x := by
  rw [read, ShapePt.coords_map, coords_univPt]
  rfl

@[simp] lemma read_map (x : (shape R m n).obj.X.pt A) (f : A →+* B) :
    read (x.map f) = (read x).map f := by
  apply ShapePt.coords_injective
  rw [coords_read, ShapePt.coords_map, coords_read]
  exact AP.atPt_map ..

lemma read_ext {x y : (shape R m n).obj.X.pt A}
    (hb : (shape R m n).obj.π.pt x = (shape R m n).obj.π.pt y)
    (he : read x = read y) : x = y :=
  (shape R m n).pt_ext hb (show _ from
    (coords_read x).symm.trans ((congrArg ShapePt.coords he).trans (coords_read y)))

def write (s : (Sp R).pt A) (x : ShapePt m n A) : (shape R m n).obj.X.pt A :=
  Sp.pt (x.lift s.toRingHom)

@[simp] lemma read_write (s : (Sp R).pt A) (x : ShapePt m n A) :
    read (write s x) = x := by
  rw [read]
  change (univPt R m n).map (Sp.pt (x.lift s.toRingHom)).toRingHom = x
  rw [Sp.toRingHom_pt, map_lift]

@[simp] lemma base_write (s : (Sp R).pt A) (x : ShapePt m n A) :
    (shape R m n).obj.π.pt (write s x) = s := by
  change (Sp.map (shapeBase R m n)).pt (Sp.pt (x.lift s.toRingHom)) = _
  rw [Sp.map_pt, Sp.toRingHom_pt, lift_comp_base, Sp.pt_toRingHom]

@[simp] lemma map_write (s : (Sp R).pt A) (x : ShapePt m n A) (f : A →+* B) :
    (write s x).map f = write (s.map f) (x.map f) := by
  apply read_ext
  · rw [base_write, Scheme.pt.pt_map, base_write]
  · simp

def ptEquiv (m n : ℕ) (s : (Sp R).pt A) : (shape R m n).obj.pt s ≃ ShapePt m n A where
  toFun x := read x.1
  invFun x := ⟨write s x, base_write ..⟩
  left_inv x :=
    Subtype.ext (read_ext ((base_write ..).trans x.2.symm) (read_write ..))
  right_inv _ := read_write ..

variable {X : SchFT R}

section

variable (F : ∀ {A : Type} [CommRing A], X.X.pt A → ShapePt m n A)
  (h : ∀ {A B : Type} [CommRing A] [CommRing B] (x : X.X.pt A) (f : A →+* B),
      F (x.map f) = (F x).map f)

include h in
lemma exists_toShape :
    ∃ g : X ⟶ (shape R m n).obj,
      ∀ {A : Type} [CommRing A] (x : X.X.pt A), read (g.hom.pt x) = F x := by
  obtain ⟨g, hg⟩ := Scheme.exists_hom_of_pt
    (fun x => write (X.π.pt x) (F x))
    (by intro _ _ _ _ x f; rw [map_write, Scheme.pt.pt_map, h])
  have ov : g ≫ (shape R m n).obj.π = X.π := by
    apply Scheme.Hom.ext_pt
    intro _ _ x
    rw [Scheme.pt.pt_comp, hg, base_write]
  refine ⟨⟨g, ov⟩, fun _ => (congrArg read (hg _)).trans (read_write ..)⟩

/-- To map into the shape it suffices to give coordinates, naturally. -/
def toShape : X ⟶ (shape R m n).obj := (exists_toShape F h).choose

lemma read_toShape (x : X.X.pt A) :
    read ((toShape F h).hom.pt x) = F x :=
  (exists_toShape F h).choose_spec x

end

lemma hom_ext (f g : X ⟶ (shape R m n).obj)
    (h : ∀ {A : Type} [CommRing A] (x : X.X.pt A), read (f.hom.pt x) = read (g.hom.pt x)) :
    f = g := by
  apply SFT.Hom.ext
  apply Scheme.Hom.ext_pt
  intro A _ x
  refine read_ext ?_ (h x)
  simp only [← Scheme.pt.pt_comp, f.over, g.over]

variable {S : Type} [CommRing S]

/-- Coefficient change on shape rings. -/
def ringMap (σ : R →+* S) (m n : ℕ) : ShapeRing R m n →+* ShapeRing S m n :=
  (univPt S m n).lift ((shapeBase S m n).comp σ)

lemma ringMap_comp_base (σ : R →+* S) (m n : ℕ) :
    (ringMap σ m n).comp (shapeBase R m n) = (shapeBase S m n).comp σ :=
  lift_comp_base ..

lemma map_ringMap (σ : R →+* S) (m n : ℕ) :
    (univPt R m n).map (ringMap σ m n) = univPt S m n :=
  map_lift ..

def shapeMap (σ : R →+* S) (m n : ℕ) :
    (shape S m n).obj.X ⟶ (shape R m n).obj.X :=
  Sp.map (ringMap σ m n)

lemma read_shapeMap (σ : R →+* S) (x : (shape S m n).obj.X.pt A) :
    read ((shapeMap σ m n).pt x) = read x := by
  change (univPt R m n).map ((Sp.map (ringMap σ m n)).pt x).toRingHom = _
  rw [Sp.map_pt, Sp.toRingHom_pt, ShapePt.map_comp, map_ringMap]
  rfl

/-- Shape commutes with base change. -/
def shapeCart (σ : R →+* S) (m n : ℕ) :
    SFT.Cart (Sp.map σ) (shape S m n).obj (shape R m n).obj where
  hom := shapeMap σ m n
  pb := by
    have w : shapeMap σ m n ≫ (shape R m n).obj.π =
        (shape S m n).obj.π ≫ Sp.map σ := by
      change Sp.map (ringMap σ m n) ≫ Sp.map (shapeBase R m n) =
        Sp.map (shapeBase S m n) ≫ Sp.map σ
      rw [← Sp.map_comp, ringMap_comp_base, Sp.map_comp]
    refine IsPullback.of_pt w ?_ ?_
    · intro _ _ _ _ h₁ h₂
      exact read_ext h₂ (by simpa only [read_shapeMap] using congrArg read h₁)
    · intro _ _ x s h
      refine ⟨write s (read x), read_ext ?_ ?_, base_write ..⟩
      · rw [← Scheme.pt.pt_comp, w, Scheme.pt.pt_comp, base_write, h]
      · rw [read_shapeMap, read_write]

@[simp] lemma read_shapeCart (σ : R →+* S) (x : (shape S m n).obj.X.pt A) :
    read ((shapeCart σ m n).hom.pt x) = read x :=
  read_shapeMap ..

def shapeBC (σ : R →+* S) (m n : ℕ) :
    (shape R m n).obj.baseChange (Sp.map σ) ≅ (shape S m n).obj :=
  (SFT.cart ..).iso (shapeCart σ m n)

abbrev standardCart (σ : R →+* S) (r : ℕ) :
    SFT.Cart (Sp.map σ) (standard S r).obj (standard R r).obj :=
  shapeCart σ r r

abbrev standardBC (σ : R →+* S) (r : ℕ) :
    (standard R r).obj.baseChange (Sp.map σ) ≅ (standard S r).obj :=
  shapeBC σ r r

end Test
end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces
