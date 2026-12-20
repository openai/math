module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cup
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish
import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open Function (Injective Surjective Bijective)
open scoped TensorProduct DirectSum

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
open Et

variable {k : Type} [Field k] {X Y Z U : Scheme.{0}} {l : ℕ} [Fact l.Prime]

/-! ### Finiteness -/

/-- Étale cohomology finite, bounded above with a bound independent
of the power of ℓ. -/
structure IsFinite (X : Scheme.{0}) (l : ℕ) : Prop where
  finite (a : ℕ) (i : ℤ) : Finite (Et.cohom (ZMod (l^a)) X i)
  bdd : ∃ n : ℤ, ∀ i > n, ∀ a : ℕ, Subsingleton (Et.cohom (ZMod (l^a)) X i)

/-- Étale finiteness for smooth or proper schemes. -/
class Finiteness : Prop where
  smooth {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (f : X ⟶ Sp k) [IsSFT f] [Smooth f] {l : ℕ} [Fact l.Prime]
    (hl : (l : k) ≠ 0) : IsFinite X l
  proper {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (f : X ⟶ Sp k) [IsProper f] {l : ℕ} [Fact l.Prime]
    (hl : (l : k) ≠ 0) : IsFinite X l

namespace IsFinite

variable (h : IsFinite X l) (i : ℤ)
include h

lemma tower (a : ℕ) : Finite (Et.tower X l i a) := h.finite a i

lemma finiteZ : Module.Finite ℤ_[l] (cohomZ X l i) := by
  have := h.tower i
  exact (Et.strict_tower X l i).finite

lemma finiteQ : Module.Finite ℚ_[l] (cohomQ X l i) := by
  have := h.tower i
  exact (Et.strict_tower X l i).finite_rat

end IsFinite

lemma vanZ {i : ℤ} (h : ∀ a : ℕ, Subsingleton (Et.cohom (ZMod (l^a)) X i)) :
    Subsingleton (cohomZ X l i) :=
  ⟨fun x y => by ext a; exact (h a).elim _ _⟩

lemma vanQ {i : ℤ} (h : ∀ a : ℕ, Subsingleton (Et.cohom (ZMod (l^a)) X i)) :
    Subsingleton (cohomQ X l i) := by
  have : Subsingleton (tower X l i).Lim := vanZ h
  unfold cohomQ Deep.ATower.Rat
  infer_instance

lemma IsFinite.bddQ (h : IsFinite X l) :
    ∃ n : ℤ, ∀ i > n, Subsingleton (cohomQ X l i) := by
  obtain ⟨n, hn⟩ := h.bdd
  exact ⟨n, fun i hi => vanQ (hn i hi)⟩

lemma neg (A : Type*) [AddCommGroup A] {i : ℤ} (hi : i < 0) :
    Subsingleton (Et.cohom A X i) := by
  unfold cohom cochain
  have := (Et.coeff_isGE A X).Rsections i hi
  infer_instance

lemma negQ {i : ℤ} (hi : i < 0) : Subsingleton (cohomQ X l i) :=
  vanQ (fun _ => neg _ hi)

variable {J : Type*} [Category* J] (W : Cell J) (F : J ⥤ Scheme.{0})

/-- Finiteness on arbitrary cells via devissage as in FiniteCell. -/
lemma finite_HEX (h : ∀ x : W.ι, IsFinite (F.obj (W.X x)) l) (a : ℕ) (i : ℤ) :
    Finite (W.HEX F (ZMod (l^a)) i) := by
  let R := ZMod (l^a)
  suffices Module.Finite R (W.HEX F R i) from Module.finite_of_finite R
  refine W.finite_H (P := Et.via F R) R fun x => ?_
  exact @Module.Finite.of_finite _ _ _ _ _ ((h x).finite a _)

lemma finite_ETZX (h : ∀ x : W.ι, IsFinite (F.obj (W.X x)) l) (i : ℤ) :
    Module.Finite ℤ_[l] (W.ETZX F l i) := by
  have (a : ℕ) : Finite (W.etTowerX F l i a) := finite_HEX W F h a i
  exact (W.strict_etTowerX F l i).finite

lemma finite_ETX (h : ∀ x : W.ι, IsFinite (F.obj (W.X x)) l) (i : ℤ) :
    Module.Finite ℚ_[l] (W.ETX F l i) := by
  have (a : ℕ) : Finite (W.etTowerX F l i a) := finite_HEX W F h a i
  exact (W.strict_etTowerX F l i).finite_rat

/-! ### Künneth -/

section
variable (l)

abbrev KSum (X Y : Scheme.{0}) (n : ℤ) :=
  ⨁ i : ℤ, cohomQ X l i ⊗[ℚ_[l]] cohomQ Y l (n - i)

def kInc (X Y : Scheme.{0}) (n i : ℤ) :
    cohomQ X l i →ₗ[ℚ_[l]] cohomQ Y l (n - i) →ₗ[ℚ_[l]] KSum l X Y n :=
  (TensorProduct.mk _ _ _).compr₂ (DirectSum.lof ℚ_[l] ℤ
    (fun i => cohomQ X l i ⊗[ℚ_[l]] cohomQ Y l (n - i)) i)

def kMap (f : Z ⟶ X) (g : Z ⟶ Y) (n : ℤ) :
    KSum l X Y n →ₗ[ℚ_[l]] cohomQ Z l n :=
  DirectSum.toModule _ _ _ (fun _ =>
    TensorProduct.lift ((cupQ _ (by omega)).compl₁₂ (pullQ l _ f) (pullQ l _ g)))

variable {l} {n : ℤ}

lemma kMap_lof (f : Z ⟶ X) (g : Z ⟶ Y) (i : ℤ)
    (x : cohomQ X l i) (y : cohomQ Y l (n-i)) :
    kMap l f g n (DirectSum.lof ℚ_[l] _ _ i (x ⊗ₜ y)) =
      cupQ l (by omega) (pullQ l _ f x) (pullQ l _ g y) := by
  rw [kMap, DirectSum.toModule_lof]
  rfl

@[simp] lemma kMap_inc (f : Z ⟶ X) (g : Z ⟶ Y) (i : ℤ)
    (x : cohomQ X l i) (y : cohomQ Y l (n-i)) :
    kMap l f g n (kInc l X Y n i x y) =
      cupQ l (by omega) (pullQ l _ f x) (pullQ l _ g y) :=
  kMap_lof ..

/-- As `Deep.Weil.Coh.xSum_induction`. -/
@[elab_as_elim] lemma kSum_induction {P : KSum l X Y n → Prop} (x : KSum l X Y n)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (inc : ∀ i x y, P (kInc l X Y n i x y)) : P x := by
  refine DirectSum.induction_on x zero (fun i u => ?_) add
  induction u using TensorProduct.inductionOn with
  | tmul x y => exact inc i x y
  | add _ _ h g => rw [map_add]; exact add _ _ h g

end

def IsProduct (l : ℕ) [Fact l.Prime] (f : Z ⟶ X) (g : Z ⟶ Y) : Prop :=
  ∀ n, Bijective (kMap l f g n)

@[elab_as_elim] lemma IsProduct.induction {f : Z ⟶ X} {g : Z ⟶ Y}
    (h : IsProduct l f g) {n : ℤ} {P : cohomQ Z l n → Prop} (x : cohomQ Z l n)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (cup : ∀ i x y, P (cupQ l (by omega) (pullQ l i f x) (pullQ l (n-i) g y))) :
    P x := by
  obtain ⟨x,rfl⟩ := (h n).2 x
  induction x using kSum_induction with
  | zero => rwa [map_zero]
  | add _ _ h g => rw [map_add]; exact add _ _ h g
  | inc => rw [kMap_inc]; exact cup ..

/-- Rational Künneth with second factor proper. -/
class Kunneth : Prop where
  proper {k : Type} [Field k] [IsAlgClosed k] {X Y Z : Scheme.{0}}
    {f : Z ⟶ X} {g : Z ⟶ Y} {a : X ⟶ Sp k} {b : Y ⟶ Sp k} [IsProper b]
    (sq : IsPullback f g a b) {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0)
    (hx : IsFinite X l) : IsProduct l f g

/-! ### Weak Lefschetz -/

/-- We only need WL when `k` is the algebraic closure of a finite field.
Use an intrinsic additional hypothesis on the algebraically closed field. -/
def FF (k : Type) [Field k] : Prop := ∀ x : k, ∃ n : ℕ, 1 < n ∧ x ^ n = x

structure IsWL (l d : ℕ) (z : Z ⟶ X) : Prop where
  inj (a : ℕ) {i : ℤ} (hi : i < d) :
    Injective (Et.pullH (ZMod (l^a)) z i)
  surj (a : ℕ) {i : ℤ} (hi : i + 1 < d) :
    Surjective (Et.pullH (ZMod (l^a)) z i)

lemma IsWL.injQ {z : Z ⟶ X} {d : ℕ} (h : IsWL l d z) {i : ℤ} (hi : i < d) :
    Injective (Et.pullQ l i z) :=
  (Et.pullTower l i z).rat_injective (fun a => h.inj a hi)

lemma IsWL.bijQ {z : Z ⟶ X} {d : ℕ} (h : IsWL l d z) {i : ℤ} (hi : i + 1 < d) :
    Bijective (Et.pullQ l i z) :=
  (Et.pullTower l i z).rat_bijective (fun a => ⟨h.inj a (by omega), h.surj a hi⟩)

/-- Affine vanishing. -/
class AffineVanishing : Prop where
  van {k : Type} [Field k] [IsAlgClosed k] (hk : FF k)
    {X : Scheme.{0}} (f : X ⟶ Sp k) (d : ℕ)
    [SmoothOfRelativeDimension d f] [IsAffine X]
    {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0) (a : ℕ)
    {i : ℤ} (hi : d < i) :
    Subsingleton (Et.cohom (ZMod (l^a)) X i)

/-- Weak Lefschetz for a proper scheme, closed subscheme with smooth
affine complement of relative dimension d over the field. -/
class WeakLefschetz : Prop where
  wl {k : Type} [Field k] [IsAlgClosed k] (hk : FF k)
    {X Z U : Scheme.{0}} (f : X ⟶ Sp k) [IsProper f] (d : ℕ)
    (z : Z ⟶ X) [IsClosedImmersion z]
    (j : U ⟶ X) [IsOpenImmersion j]
    (h : Set.range j = (Set.range z)ᶜ)
    [SmoothOfRelativeDimension d (j ≫ f)] [IsAffine U]
    {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0) : IsWL l d z

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
