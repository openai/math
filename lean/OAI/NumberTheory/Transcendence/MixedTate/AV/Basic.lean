module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# `AGp S`: commutative algebraic groups

Shared across papers 2, 3 and 4. We specify group structures and
homomorphisms as natural operations on points. These come from unique
scheme morphisms by Yoneda + affine covers.

* `G.alg : SFT S`, `G.pt s` for `s : S.pt R`. For `x : G.pt s`, use
  `x.val` and `x.property`. Construct such points with `G.mkPt`.
* `G.map φ h` for `φ : R →+* R'`, `h : s.map φ = s'`. Use explicit
  types `(φ : R →+* R')` if coercions.
* Use `f : G ⟶ H`, `f.pt s`, `f.naturality`. Preadditive.
* `G.End` abbrev for `G ⟶ G`, ring instance via `CategoryTheory.End G`.
* `Presentation` is a constructor for `AGp S`.
* Defeq `G.pt s` with `G.alg.pt s`, at default (not instances)
  transparency; explicit conversion via `G.rawEquiv` if desired.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {S : Scheme.{0}} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {s : S.pt R} {s' : S.pt R'} {s'' : S.pt R''}

def AGp.transferPt (X : SFT S) (φ : R →+* R') (h : s.map φ = s')
    (x : X.pt s) : X.pt s' :=
  ⟨x.val.map φ, by rw [Scheme.pt.pt_map, x.property, h]⟩

/-- Commutative group scheme separated finite type over `S`. -/
structure AGp (S : Scheme.{0}) where
  alg : SFT S
  grp {R : Type} [CommRing R] (s : S.pt R) : AddCommGroup (alg.pt s)
  naturality {R R' : Type} [CommRing R] [CommRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s')
      (x y : alg.pt s) :
    letI := grp s
    letI := grp s'
    AGp.transferPt alg φ h (x + y) =
      AGp.transferPt alg φ h x + AGp.transferPt alg φ h y

namespace AGp

/-- Points over the base point `s`. Defeq `G.alg.pt s`. -/
def pt (G : AGp S) (s : S.pt R) := G.alg.pt s

variable {G H K : AGp S}

instance : AddCommGroup (G.pt s) := G.grp s

def rawEquiv (G : AGp S) (s : S.pt R) : G.pt s ≃ G.alg.pt s where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

def pt.val (x : G.pt s) : G.alg.X.pt R := (G.rawEquiv s x).val

@[simp] lemma rawEquiv_val (x : G.pt s) : (G.rawEquiv s x).val = x.val := rfl

@[simp] lemma val_symm_rawEquiv (x : G.alg.pt s) :
    ((G.rawEquiv s).symm x).val = x.val := rfl

@[simp] lemma pt.property (x : G.pt s) : G.alg.π.pt x.val = s :=
  (G.rawEquiv s x).property

def mkPt (G : AGp S) (x : G.alg.X.pt R) (h : G.alg.π.pt x = s) : G.pt s :=
  (G.rawEquiv s).symm ⟨x,h⟩

@[simp] lemma val_mkPt (x : G.alg.X.pt R) (h : G.alg.π.pt x = s) :
    (G.mkPt x h).val = x := rfl

@[simp] lemma mkPt_val (x : G.pt s) : G.mkPt x.val x.property = x := rfl

@[ext] lemma pt.ext {x y : G.pt s} (h : x.val = y.val) : x = y := Subtype.ext h

def map (G : AGp S) (φ : R →+* R') (h : s.map φ = s') : G.pt s →+ G.pt s' :=
  .mk' (transferPt G.alg φ h) (G.naturality φ h)

lemma val_map (φ : R →+* R') (h : s.map φ = s') (x : G.pt s) :
    (G.map φ h x).val = x.val.map φ := rfl

@[simp] lemma map_id (x : G.pt s) :
    G.map (.id R) s.map_id x = x :=
  pt.ext x.val.map_id

@[simp] lemma map_map (φ : R →+* R') (h : s.map φ = s')
    (ψ : R' →+* R'') (h' : s'.map ψ = s'') (x : G.pt s) :
    G.map ψ h' (G.map φ h x) =
      G.map (ψ.comp φ) (by rw [← s.map_map, h, h']) x :=
  pt.ext (x.val.map_map φ ψ)

lemma map_congr {φ ψ : R →+* R'} {h : s.map φ = s'} {h' : s.map ψ = s'}
    (w : φ = ψ) : G.map φ h = G.map ψ h' := by
  subst ψ; rfl

/-- Base change along a ring isomorphism, as an additive equivalence. -/
def mapEquiv (G : AGp S) (e : R ≃+* R') (h : s.map (e : R →+* R') = s') :
    G.pt s ≃+ G.pt s' where
  __ := G.map (e : R →+* R') h
  invFun := G.map (e.symm : R' →+* R) (by rw [← h]; simp)
  left_inv x := by simp
  right_inv x := by simp

@[simp] lemma mapEquiv_apply (e : R ≃+* R') (h : s.map (e : R →+* R') = s')
    (x : G.pt s) : G.mapEquiv e h x = G.map (e : R →+* R') h x := rfl

@[simp] lemma symm_mapEquiv (e : R ≃+* R') (h : s.map (e : R →+* R') = s') :
    (G.mapEquiv e h).symm = G.mapEquiv e.symm (by rw [← h]; simp) := rfl

/-- Homomorphisms, defined as natural transformations of point functors
which respect addition. Use the notation `G ⟶ H`. -/
structure Hom (G H : AGp S) where
  pt {R : Type} [CommRing R] (s : S.pt R) : G.pt s →+ H.pt s
  naturality {R R' : Type} [CommRing R] [CommRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s')
      (x : G.pt s) :
    pt s' (G.map φ h x) = H.map φ h (pt s x)

instance : Category (AGp S) where
  Hom := Hom
  id G := ⟨fun _ => .id _, fun _ _ _ => rfl⟩
  comp f g := ⟨fun s => (g.pt s).comp (f.pt s), fun φ h x => by simp [f.naturality, g.naturality]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] lemma Hom.ext {f g : G ⟶ H}
    (h : ∀ {R : Type} [CommRing R] (s : S.pt R) (x : G.pt s), f.pt s x = g.pt s x) :
    f = g := by
  cases f; cases g
  congr
  funext _ _ s
  exact AddMonoidHom.ext (h s)

attribute [simp] Hom.naturality

@[simp] lemma id_pt : (𝟙 G : G ⟶ G).pt s = .id _ := rfl

@[simp] lemma comp_pt (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).pt s = (g.pt s).comp (f.pt s) := rfl

lemma congr_pt {f g : G ⟶ H} (w : f = g) (x : G.pt s) :
    f.pt s x = g.pt s x := by subst g; rfl

instance : Preadditive (AGp S) where
  homGroup A B :=
    letI : Add (A ⟶ B) :=
      ⟨fun f g => ⟨fun s => f.pt s + g.pt s, by intros; simp⟩⟩
    letI : Zero (A ⟶ B) :=
      ⟨⟨fun _ => 0, by intros; simp⟩⟩
    letI : Neg (A ⟶ B) :=
      ⟨fun f => ⟨fun s => -f.pt s, by intros; simp⟩⟩
    letI : Sub (A ⟶ B) :=
      ⟨fun f g => ⟨fun s => f.pt s - g.pt s, by intros; simp⟩⟩
    letI : SMul ℕ (A ⟶ B) :=
      ⟨fun n f => ⟨fun s => n • f.pt s, by intros; simp⟩⟩
    letI : SMul ℤ (A ⟶ B) :=
      ⟨fun n f => ⟨fun s => n • f.pt s, by intros; simp⟩⟩
    let eval : (A ⟶ B) → (R : Type) → [CommRing R] → (s : S.pt R) → (A.pt s →+ B.pt s) :=
      fun f _ _ => f.pt
    Function.Injective.addCommGroup eval (fun _ _ h => Hom.ext fun {_} _ s x =>
      congrArg (fun g => g _ s x) h) rfl
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ f g h := Hom.ext fun s x =>
    map_add (h.pt s) (f.pt s x) (g.pt s x)
  comp_add _ _ _ _ _ _ := rfl

@[simp] lemma zero_pt : (0 : G ⟶ H).pt s = 0 := rfl

@[simp] lemma add_pt (f g : G ⟶ H) : (f + g).pt s = f.pt s + g.pt s := rfl

@[simp] lemma neg_pt (f : G ⟶ H) : (-f).pt s = -f.pt s := rfl

@[simp] lemma sub_pt (f g : G ⟶ H) : (f - g).pt s = f.pt s - g.pt s := rfl

@[simp] lemma nsmul_pt (n : ℕ) (f : G ⟶ H) : (n • f).pt s = n • f.pt s := rfl

@[simp] lemma zsmul_pt (n : ℤ) (f : G ⟶ H) : (n • f).pt s = n • f.pt s := rfl

def evalHom (G H : AGp S) (s : S.pt R) : (G ⟶ H) →+ G.pt s →+ H.pt s where
  toFun f := f.pt s
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma evalHom_apply (f : G ⟶ H) :
    evalHom G H s f = f.pt s := rfl

@[simp] lemma sum_pt {ι : Type*} (t : Finset ι) (f : ι → (G ⟶ H)) :
    (∑ i ∈ t, f i).pt s = ∑ i ∈ t, (f i).pt s :=
  map_sum (evalHom G H s) _ _

/-- Use `G.End` for the endomorphism ring; product is composition. -/
abbrev End (G : AGp S) := G ⟶ G

instance endRing : Ring (End G) := inferInstanceAs (Ring (CategoryTheory.End G))

lemma end_one : (1 : G.End) = 𝟙 G := rfl

lemma end_mul (f g : G.End) : f * g = g ≫ f := rfl

@[simp] lemma one_pt : (1 : G.End).pt s = .id _ := rfl

@[simp] lemma mul_pt (f g : G.End) :
    (f * g).pt s = (f.pt s).comp (g.pt s) := rfl

lemma end_natCast (n : ℕ) : (n : G.End) = n • 𝟙 G := by rw [← end_one, nsmul_one]

lemma end_intCast (n : ℤ) : (n : G.End) = n • 𝟙 G := by rw [← end_one, zsmul_one]

@[simp] lemma natCast_pt (n : ℕ) : (n : G.End).pt s = n • AddMonoidHom.id _ := by
  rw [end_natCast, nsmul_pt, id_pt]

@[simp] lemma intCast_pt (n : ℤ) : (n : G.End).pt s = n • AddMonoidHom.id _ := by
  rw [end_intCast, zsmul_pt, id_pt]

@[simp] lemma hom_inv_pt (e : G ≅ H) (x : G.pt s) :
    e.inv.pt s (e.hom.pt s x) = x := congr_pt e.hom_inv_id _

@[simp] lemma inv_hom_pt (e : G ≅ H) (x : H.pt s) :
    e.hom.pt s (e.inv.pt s x) = x := congr_pt e.inv_hom_id _

/-- An isomorphism induces pointwise group isomorphisms. -/
def ptEquiv (e : G ≅ H) (s : S.pt R) : G.pt s ≃+ H.pt s where
  __ := e.hom.pt s
  invFun := e.inv.pt s
  left_inv := hom_inv_pt e
  right_inv := inv_hom_pt e

@[simp] lemma ptEquiv_apply (e : G ≅ H) (x : G.pt s) :
    ptEquiv e s x = e.hom.pt s x := rfl

@[simp] lemma ptEquiv_symm (e : G ≅ H) :
    (ptEquiv e s).symm = ptEquiv e.symm s := rfl

lemma bijective_pt (f : G ⟶ H) [IsIso f] (s : S.pt R) : Function.Bijective (f.pt s) :=
  (ptEquiv (asIso f) s).bijective

def isoMk (e : ∀ {R : Type} [CommRing R] (s : S.pt R), G.pt s ≃+ H.pt s)
    (he : ∀ {R R' : Type} [CommRing R] [CommRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s') (x : G.pt s),
      e s' (G.map φ h x) = H.map φ h (e s x)) : G ≅ H where
  hom := ⟨fun s => (e s).toAddMonoidHom, he⟩
  inv :=
    { pt := fun s => (e s).symm.toAddMonoidHom
      naturality := fun {R R' _ _ s s'} φ h y =>
        (e s').injective (by simp [he]) }
  hom_inv_id := Hom.ext fun s => (e s).symm_apply_apply
  inv_hom_id := Hom.ext fun s => (e s).apply_symm_apply

@[simp] lemma isoMk_hom_pt (e : ∀ {R : Type} [CommRing R] (s : S.pt R), G.pt s ≃+ H.pt s)
    (he) : (isoMk e he).hom.pt s = (e s).toAddMonoidHom := rfl

@[simp] lemma isoMk_inv_pt (e : ∀ {R : Type} [CommRing R] (s : S.pt R), G.pt s ≃+ H.pt s)
    (he) : (isoMk e he).inv.pt s = (e s).symm.toAddMonoidHom := rfl

lemma isIso_of_bijective_pt (f : G ⟶ H)
    (h : ∀ {R : Type} [CommRing R] (s : S.pt R), Function.Bijective (f.pt s)) : IsIso f :=
  (isoMk (fun s => .ofBijective _ (h s)) f.naturality).isIso_hom

section OverRing

variable {k : Type} [CommRing k] {A B : AGp (Sp k)} {p : (Sp k).pt R} {p' : (Sp k).pt R'}

abbrev ratPt (A : AGp (Sp k)) := A.pt (Sp.pt (.id k))

/-- Map a rational point to an R-valued point. -/
def ratMap (A : AGp (Sp k)) (p : (Sp k).pt R) : A.ratPt →+ A.pt p :=
  A.map p.toRingHom (by simp)

lemma val_ratMap (p : (Sp k).pt R) (x : A.ratPt) :
    (A.ratMap p x).val = x.val.map p.toRingHom := rfl

lemma ratMap_sp (ι : k →+* R) :
    A.ratMap (Sp.pt ι) = A.map ι (by simp) :=
  map_congr (Sp.toRingHom_pt ι)

@[simp] lemma ratMap_id (x : A.ratPt) : A.ratMap (Sp.pt (.id k)) x = x := by
  rw [ratMap_sp, map_id]

@[simp] lemma map_ratMap (φ : R →+* R') (h : p.map φ = p') (x : A.ratPt) :
    A.map φ h (A.ratMap p x) = A.ratMap p' x := by
  subst p'
  apply pt.ext
  simp [val_map, val_ratMap]

@[simp] lemma pt_ratMap (p : (Sp k).pt R) (f : A ⟶ B) (x : A.ratPt) :
    f.pt p (A.ratMap p x) = B.ratMap p (f.pt _ x) :=
  f.naturality _ _ _

end OverRing

/-- Builder: giving natural "coordinates" for points of `X` which already
have additive structures. -/
structure Presentation (X : SFT S) where
  fiber {R : Type} [CommRing R] (s : S.pt R) : Type
  [grp {R : Type} [CommRing R] (s : S.pt R) : AddCommGroup (fiber s)]
  coord {R : Type} [CommRing R] (s : S.pt R) : X.pt s ≃ fiber s
  act {R R' : Type} [CommRing R] [CommRing R']
    {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s') :
    fiber s →+ fiber s'
  naturality {R R' : Type} [CommRing R] [CommRing R']
    {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s') (x : X.pt s) :
    coord s' (transferPt X φ h x) = act φ h (coord s x)

namespace Presentation

attribute [instance] grp

variable {X : SFT S} (P : Presentation X)

/-- Transfer the group structure. -/
def obj : AGp S where
  alg := X
  grp s := (P.coord s).addCommGroup
  naturality := by
    intro R R' _ _ s s' φ h x y
    apply (P.coord s').injective
    rw [P.naturality]
    change P.act φ h (P.coord s ((P.coord s).symm _)) =
      P.coord s' ((P.coord s').symm _)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_add]
    exact congrArg₂ (· + ·) (P.naturality φ h x).symm (P.naturality φ h y).symm

/-- Definitionally, this additive equivalence is `P.coord s` endowed
with the extra structure. -/
def equiv (s : S.pt R) : P.obj.pt s ≃+ P.fiber s :=
  (P.coord s).addEquiv

lemma equiv_map (φ : R →+* R') (h : s.map φ = s') (x : P.obj.pt s) :
    P.equiv s' (P.obj.map φ h x) = P.act φ h (P.equiv s x) :=
  P.naturality _ _ _

lemma map_symm_equiv (φ : R →+* R') (h : s.map φ = s') (x : P.fiber s) :
    P.obj.map φ h ((P.equiv s).symm x) = (P.equiv s').symm (P.act φ h x) := by
  apply (P.equiv s').injective
  simp [P.equiv_map]

end Presentation

end AGp
end OAI.NumberTheory.Transcendence
