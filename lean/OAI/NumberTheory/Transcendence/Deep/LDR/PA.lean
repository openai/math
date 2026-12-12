module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.CategoryTheory.Types.Basic
public import OAI.NumberTheory.Transcendence.Deep.Frob.Free
public import OAI.NumberTheory.Transcendence.Deep.Tray.PLRing

/-!
# Prelog algebras

Working over base ring B, with *trivial prelog*. No cancellativity/logification assumptions.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.LDR

structure PA (B : Type) [CommRing B] extends PLRing.{0, 0} where
  base : B →+* A

namespace PA

variable {B C : Type} [CommRing B] [CommRing C]

structure Hom (P Q : PA B) extends PLRing.Hom P.toPLRing Q.toPLRing where
  over : ring.comp P.base = Q.base

@[implicit_reducible] instance : Category (PA B) where
  Hom := Hom
  id _ := ⟨.id _, rfl⟩
  comp f g := ⟨g.toHom.comp f.toHom,
    (RingHom.comp_assoc ..).trans (by rw [f.over, g.over])⟩

variable {P Q R : PA B}


@[simp] lemma id_toHom (P : PA B) : (𝟙 P : P ⟶ P).toHom = .id _ := rfl
@[simp] lemma comp_toHom (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).toHom = g.toHom.comp f.toHom := rfl

@[simp] lemma Hom.base (f : Hom P Q) (x : B) :
    f.ring (P.base x) = Q.base x :=
  RingHom.congr_fun f.over x

lemma hom_ext {f g : P ⟶ Q} (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; cases h; rfl

@[ext] lemma ext {f g : P ⟶ Q} (h : ∀ x, f.ring x = g.ring x) (g' : ∀ x, f.map x = g.map x) :
    f = g :=
  hom_ext (PLRing.Hom.ext (RingHom.ext h) (MonoidHom.ext g'))

/-- Restrict scalars. -/
@[implicit_reducible] def res (i : B →+* C) : PA C ⥤ PA B where
  obj P := ⟨P.toPLRing, P.base.comp i⟩
  map f := ⟨f.toHom, RingHom.ext fun _ => Hom.base f _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma res_map (i : B →+* C) {P Q : PA C} (f : P ⟶ Q) :
    ((res i).map f).toHom = f.toHom := rfl

/-- Ordinary polynomial extension (monoid unchanged). -/
abbrev poly (σ : Type) (P : PA B) : PA B :=
  ⟨(P.log.push (MvPolynomial.C (σ := σ))).bundle, MvPolynomial.C.comp P.base⟩


open MvPolynomial (X)

def coeff (σ : Type) (P : PA B) : P ⟶ poly σ P :=
  ⟨(P.log.pushHom MvPolynomial.C).bundle, rfl⟩

@[simp] lemma coeff_ring (σ : Type) : (P.coeff σ).ring = MvPolynomial.C := rfl
@[simp] lemma coeff_map (σ : Type) : (P.coeff σ).map = .id _ := rfl

variable {σ : Type}

def Hom.eval₂ (f : P ⟶ Q) (x : σ → Q.A) : poly σ P ⟶ Q where
  ring := MvPolynomial.eval₂Hom f.ring x
  log := ⟨f.map, fun m => (f.comm m).trans (MvPolynomial.eval₂Hom_C ..).symm⟩
  over := RingHom.ext fun _ => (MvPolynomial.eval₂Hom_C ..).trans (Hom.base f _)

@[simp] lemma eval₂_ring (f : P ⟶ Q) (x : σ → Q.A) :
    (Hom.eval₂ f x).ring = MvPolynomial.eval₂Hom f.ring x := rfl

@[simp] lemma eval₂_map (f : P ⟶ Q) (x : σ → Q.A) :
    (Hom.eval₂ f x).map = f.map := rfl

@[simp] lemma coeff_eval₂ (f : P ⟶ Q) (x : σ → Q.A) :
    P.coeff σ ≫ Hom.eval₂ f x = f :=
  ext (fun _ => MvPolynomial.eval₂Hom_C ..) (fun _ => rfl)

lemma poly_ext {f g : poly σ P ⟶ Q} (hc : P.coeff σ ≫ f = P.coeff σ ≫ g)
    (hx : ∀ i, f.ring (X i) = g.ring (X i)) :
    f = g :=
  hom_ext <| PLRing.Hom.ext (MvPolynomial.ringHom_ext
    (fun x => congrArg (fun t : P ⟶ Q => t.ring x) hc)
    hx) (congrArg (fun t : P ⟶ Q => t.map) hc)


def Hom.mapPoly (σ : Type) (f : P ⟶ Q) : poly σ P ⟶ poly σ Q where
  ring := MvPolynomial.map f.ring
  log := ⟨f.map, fun m => show MvPolynomial.C (Q.α (f.map m)) =
    MvPolynomial.map f.ring (MvPolynomial.C (P.α m)) by rw [f.comm, MvPolynomial.map_C]⟩
  over := RingHom.ext fun _ =>
    (MvPolynomial.map_C ..).trans (congrArg _ (Hom.base f _))

@[simp] lemma mapPoly_ring (f : P ⟶ Q) (σ : Type) :
    (Hom.mapPoly σ f).ring = MvPolynomial.map f.ring := rfl

@[simp] lemma mapPoly_map (f : P ⟶ Q) (σ : Type) :
    (Hom.mapPoly σ f).map = f.map := rfl

@[implicit_reducible] def polyFunctor (σ : Type) (B : Type) [CommRing B] : PA B ⥤ PA B where
  obj := poly σ
  map := Hom.mapPoly σ
  map_id _ := ext (MvPolynomial.map_id) (fun _ => rfl)
  map_comp _ _ := ext (fun _ => (MvPolynomial.map_map ..).symm) (fun _ => rfl)


/-- Free prelog algebra (first ordinary variables, then log variables). -/
abbrev free (I J B : Type) [CommRing B] : PA B :=
  ⟨(Prelog.free (fun j : J => (X (Sum.inr j) : MvPolynomial (I ⊕ J) B))).bundle,
    MvPolynomial.C⟩


variable {I J : Type}

lemma free_α (j : J) : (free I J B).α (Prelog.FreeM.gen j) = X (Sum.inr j) :=
  Prelog.free_α_gen ..

def freeLift (P : PA B) (x : I → P.A) (z : J → P.M) : free I J B ⟶ P where
  ring := MvPolynomial.eval₂Hom P.base (Sum.elim x (P.α ∘ z))
  log := Prelog.freeHom z fun j =>
    (MvPolynomial.eval₂Hom_X' P.base (Sum.elim x (P.α ∘ z)) (Sum.inr j)).symm
  over := RingHom.ext fun _ => MvPolynomial.eval₂Hom_C ..

@[simp] lemma freeLift_X (x : I → P.A) (z : J → P.M) (i : I) :
    (P.freeLift x z).ring (X (Sum.inl i)) = x i :=
  MvPolynomial.eval₂Hom_X' P.base (Sum.elim x (P.α ∘ z)) (Sum.inl i)

@[simp] lemma freeLift_gen (x : I → P.A) (z : J → P.M) (j : J) :
    (P.freeLift x z).map (Prelog.FreeM.gen j) = z j :=
  Prelog.FreeM.lift_gen z j

lemma free_ext {f g : free I J B ⟶ P}
    (hx : ∀ i, f.ring (X (Sum.inl i)) = g.ring (X (Sum.inl i)))
    (hz : ∀ j, f.map (Prelog.FreeM.gen j) = g.map (Prelog.FreeM.gen j)) :
    f = g := by
  refine hom_ext (PLRing.Hom.ext (MvPolynomial.ringHom_ext
    (fun _ => (Hom.base f _).trans (Hom.base g _).symm) ?_) (Prelog.FreeM.hom_ext hz))
  rintro (i|j)
  · exact hx i
  · rw [← free_α, ← f.comm, ← g.comm, hz]


section Push

/-- Change ring only. -/
abbrev push (P : PA B) (f : P.A →+* C) : PA B :=
  ⟨(P.log.push f).bundle, f.comp P.base⟩

def pushHom (P : PA B) (f : P.A →+* C) : P ⟶ P.push f :=
  ⟨(P.log.pushHom f).bundle, rfl⟩

@[simp] lemma pushHom_ring (f : P.A →+* C) : (P.pushHom f).ring = f := rfl
@[simp] lemma pushHom_map (f : P.A →+* C) : (P.pushHom f).map = .id _ := rfl

def Hom.factor (u : P ⟶ Q) (f : P.A →+* C) (g : C →+* Q.A) (h : g.comp f = u.ring) :
    P.push f ⟶ Q where
  ring := g
  log := ⟨u.map, fun m => (u.comm m).trans (RingHom.congr_fun h.symm _)⟩
  over := RingHom.ext fun _ => (RingHom.congr_fun h _).trans (Hom.base u _)

@[simp] lemma factor_ring (u : P ⟶ Q) (f : P.A →+* C) (g : C →+* Q.A) (h) :
    (Hom.factor u f g h).ring = g := rfl

@[simp] lemma factor_map (u : P ⟶ Q) (f : P.A →+* C) (g : C →+* Q.A) (h) :
    (Hom.factor u f g h).map = u.map := rfl

@[simp] lemma pushHom_factor (u : P ⟶ Q) (f : P.A →+* C) (g : C →+* Q.A) (h) :
    P.pushHom f ≫ Hom.factor u f g h = u :=
  hom_ext (PLRing.Hom.ext h rfl)

end Push

end PA
end OAI.NumberTheory.Transcendence.Deep.LDR
