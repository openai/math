module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.FirstChern
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.CrystallineExtension

/-!
# Crystalline cohomology as a cohomology package

Also structural theorems: projective bundle formula, finite generation,
base change, families.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory AlgebraicGeometry CycleClass

variable (p : ℕ) [Fact p.Prime]
variable {k l R S : Type}

section
variable [CommRing k] [CharP k p]
variable (k)

def H.coh : Coh k (WittVector p k) where
  g := H p
  one := H.one p
  cup _ _ _ _ := H.cup
  one_cup _ _ := H.one_cup
  assoc _ _ _ _ _ _ _ := H.assoc
  comm _ _ _ _ := H.comm
  pull := H.pull p

def H.C1 : (H.coh p k).C1 := H.c1 p

lemma H.law (good : SchFT k → Prop) : (H.coh p k).Law good where
  pull_id _ _ := LinearMap.ext (fun x => H.pull_id p x)
  pull_comp _ _ _ f g _ := LinearMap.ext (fun x => H.pull_comp p g f x)
  pull_one _ _ f := H.pull_one p f
  pull_cup _ _ f _ _ _ := H.pull_cup p f

lemma H.c1Law (good : SchFT k → Prop) : (H.coh p k).C1Law (H.C1 p k) good where
  iso _ _ _ h := H.c1_iso p _ h
  mul _ := H.c1_mul p _
  pull _ _ f := H.pull_c1 p f

variable {k} [CommRing R]
namespace V

variable {p} (e : WittVector p k →+* R)

def coh : Coh k R where
  g X := V p X e
  one X := V.one X e
  cup _ _ _ _ := V.cup
  one_cup _ _ := V.one_cup
  assoc _ _ _ _ _ _ _ := V.assoc
  comm _ _ _ _ := V.comm
  pull := V.pull e

def C1 : (coh e).C1 := c1 e

variable (good : SchFT k → Prop)

def extension : (H.coh p k).Ext (coh e) e good where
  map _ _ := of e
  isBC _ _ := isBC e
  one _ := rfl
  cup _ _ _ _ h x y := of_cup h x y
  pull _ _ f _ x := (pull_of e f x).symm

lemma extension_withC1 : (extension e good).WithC1 (H.C1 p k) (C1 e) :=
  fun _ _ => rfl

lemma law : (coh e).Law good :=
  (extension e good).law (H.law p k _)

lemma c1Law : (coh e).C1Law (C1 e) good :=
  (extension e good).c1Law (extension_withC1 e good) (H.c1Law p k _)

end V
end

/-- Main structural results for smooth schemes.

* Projective bundle formula is integral over any perfect ring.
* For proper objects over a perfect field, crystalline cohomology
  is finite and commutes with base change among such fields.
* Frobenius (linearized) becomes invertible on inverting p.
-/
class Facts : Prop where
  pbf (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [CharP k p] [PerfectRing k p] :
    (H.coh p k).BundleFormula (H.C1 p k) (fun X => Smooth X.π)
  finite (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
      {X : SchFT k} (hs : Smooth X.π) (hp : IsProper X.π) (i : ℤ) :
    Module.Finite (WittVector p k) (H p X i)
  bc (p : ℕ) [Fact p.Prime] {k l : Type} [Field k] [CharP k p] [PerfectRing k p]
      [Field l] [CharP l p] [PerfectRing l p]
      {X : SchFT k} {Y : SchFT l} (hs : Smooth X.π) (hp : IsProper X.π)
      {τ : k →+* l} {f : Y.X ⟶ X.X} (sq : IsPullback f Y.π X.π (Sp.map τ)) (i : ℤ) :
    IsBC (WittVector.map (p := p) τ) (H.map p τ f sq.w i)
  phi (p : ℕ) [Fact p.Prime] {k R S : Type} [Field k] [CharP k p] [PerfectRing k p]
      [CommRing R] [CommRing S] (hp : IsUnit (p : S))
      {X : SchFT k} (hs : Smooth X.π) (e : WittVector p k →+* R)
      (d : WittVector p k →+* S) (σ : R →+* S)
      (s : σ.comp e = d.comp (sigma p k)) (i : ℤ) :
    IsBC σ (V.map _ (frob p X) (frob_w p X) σ s i)

namespace V

variable {p} [CommRing R] [Facts]

lemma pbf [CommRing k] [CharP k p] [PerfectRing k p] (e : WittVector p k →+* R) :
    (coh e).BundleFormula (C1 e) (fun X => Smooth X.π) :=
  (extension e _).pbf (extension_withC1 e (fun X => Smooth X.π)) (Facts.pbf p k)

variable [Field k] [CharP k p] [PerfectRing k p] {X : SchFT k}

lemma finite (hs : Smooth X.π) (hp : IsProper X.π) (e : WittVector p k →+* R) (i : ℤ) :
    Module.Finite R (V p X e i) := by
  let _ := e.toAlgebra
  have := Facts.finite p hs hp i
  exact (inferInstance :
    Module.Finite R (TensorProduct (WittVector p k) R (H p X i)))

lemma bc [Field l] [CharP l p] [PerfectRing l p] {Y : SchFT l}
    (hs : Smooth X.π) (hp : IsProper X.π)
    {τ : k →+* l} {f : Y.X ⟶ X.X} (sq : IsPullback f Y.π X.π (Sp.map τ))
    [CommRing S] {e : WittVector p k →+* R} {d : WittVector p l →+* S}
    (σ : R →+* S) (s : σ.comp e = d.comp (WittVector.map τ)) (i : ℤ) :
    IsBC σ (map τ f sq.w σ s i) :=
  (isBC e).of_comp _ (((isBC d).comp (Facts.bc p hs hp sq i)).congr s.symm
    (fun _ => (map_of ..).symm))

lemma bc_phi (hs : Smooth X.π) (hp : IsUnit (p : R))
    (e : WittVector p k →+* R) (σ : R →+* R)
    (s : σ.comp e = e.comp (sigma p k)) (i : ℤ) :
    IsBC σ (phi X e σ s i) :=
  Facts.phi p hp hs e e σ s i

end V

/-- Once we pass to a dense open, smooth proper cohomology behaves very
well under base change (here expressed on affine perfectings of the base).
The basis assertion records only the free part. -/
structure Stable [CommRing k] [CharP k p] (X : SchFT k) : Prop where
  basis (i : ℤ) : ∃ (n : ℕ) (v : Fin n → H p X i),
    ∀ {S : Type} [CommRing S] (_ : IsUnit (p : S)) (e : WittVector p k →+* S),
      ∃ b : Module.Basis (Fin n) S (V p X e i), ∀ j, b j = V.of e (v j)
  bc {l : Type} [CommRing l] [CharP l p] [PerfectRing l p]
      {Y : SchFT l} {τ : k →+* l} {f : Y.X ⟶ X.X}
      (sq : IsPullback f Y.π X.π (Sp.map τ)) (i : ℤ) :
    IsBC (WittVector.map (p := p) τ) (H.map p τ f sq.w i)

class Families : Prop where
  generic (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [IsDomain A]
      [IsNoetherianRing A] [CharP A p]
      (X : SchFT A) (hs : Smooth X.π) (hp : IsProper X.π) :
    ∃ a : A, a ≠ 0 ∧
      ∀ {B : Type} [CommRing B] [CharP B p] [PerfectRing B p]
        (σ : A →+* B), IsUnit (σ a) →
          ∀ {Y : SchFT B} {f : Y.X ⟶ X.X},
            IsPullback f Y.π X.π (Sp.map σ) → Stable p Y

lemma Stable.bcV {p : ℕ} [Fact p.Prime] [CommRing k] [CharP k p] {X : SchFT k}
    (st : Stable p X)
    [CommRing l] [CharP l p] [PerfectRing l p]
    {Y : SchFT l} {τ : k →+* l} {f : Y.X ⟶ X.X}
    (sq : IsPullback f Y.π X.π (Sp.map τ))
    [CommRing R] [CommRing S] {e : WittVector p k →+* R} {d : WittVector p l →+* S}
    (σ : R →+* S) (s : σ.comp e = d.comp (WittVector.map τ)) (i : ℤ) :
    IsBC σ (V.map τ f sq.w σ s i) :=
  (V.isBC e).of_comp _ (((V.isBC d).comp (st.bc sq i)).congr s.symm
    (fun _ => (V.map_of ..).symm))

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
