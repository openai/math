module

public import OAI.NumberTheory.Transcendence.Deep.Et.Along
public import OAI.NumberTheory.Transcendence.Deep.Et.Strict
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Proper base change for cells (interface)

An assembly node bundling the two versions used for cells:
* comparison over strictly local bases (including changes of geometric field),
* geometric fiber cohomology as germs of total-space cohomology.

For constant torsion coefficients in universe `u`.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence
open Cell

universe u

class EtCellPBC : Prop where
  strict {T S : Scheme.{0}} {A : Cell (SFT T)} {B : Cell (SFT S)}
      {g : S ⟶ T} {f : Along B A g} (hf : f.IsCart) (hp : ∀ i, IsProper (A.X i).π)
      {x : T} {y : S} (hx : IsStrictCenter x) (hy : IsStrictCenter y) (h : g y = x)
      {M : Type u} [AddCommGroup M] (ht : IsAddTorsion M) :
      (f.pullCet M).Qiso

  spread {T : Scheme.{0}} {A : Cell (SFT T)}
      {K : Type} [Field K] [IsAlgClosed K] {x : Sp K ⟶ T}
      {B : Cell (SFT (Sp K))} {f : Along B A x} (hf : f.IsCart)
      (hp : ∀ i, IsProper (A.X i).π)
      {R : Type u} [Ring R] (ht : IsAddTorsion R)
      {n : ℤ} (b : B.Het R n) :
    ∃ (D : Type) (_ : CommRing D) (g : Sp D ⟶ T) (_ : Etale g)
      (y : Sp K ⟶ Sp D) (e : y ≫ g = x) (a : (A.bch g).Het R n),
      ((isCart_bc A g).lift f y e).pullHet R n a = b
  spread_eq {T : Scheme.{0}} {A : Cell (SFT T)}
      {K : Type} [Field K] [IsAlgClosed K] {x : Sp K ⟶ T}
      {B : Cell (SFT (Sp K))} {f : Along B A x} (hf : f.IsCart)
      (hp : ∀ i, IsProper (A.X i).π)
      {R : Type u} [Ring R] (ht : IsAddTorsion R)
      {n : ℤ} {a b : A.Het R n} (h : f.pullHet R n a = f.pullHet R n b) :
    ∃ (D : Type) (_ : CommRing D) (g : Sp D ⟶ T) (_ : Etale g)
      (y : Sp K ⟶ Sp D) (_ : y ≫ g = x),
      (A.bc g).pullHet R n a = (A.bc g).pullHet R n b

namespace EtCellPBC

variable {E D : Type} [CommRing E] [CommRing D] [StrictHenselian E] [StrictHenselian D]
  {g : E →+* D} [IsLocalHom g] {A : Cell (SFT (Sp E))} {B : Cell (SFT (Sp D))}
  {f : Along B A (Sp.map g)} (hf : f.IsCart) (hp : ∀ i, IsProper (A.X i).π)
include hf hp

theorem local_qiso [EtCellPBC.{u}] {M : Type u} [AddCommGroup M] (ht : IsAddTorsion M) :
    (f.pullCet M).Qiso :=
  strict hf hp (isStrictCenter_closedPoint E) (isStrictCenter_closedPoint D)
    (IsLocalRing.comap_closedPoint g) ht

theorem local_Het [EtCellPBC.{u}] {R : Type u} [Ring R] (ht : IsAddTorsion R) (i : ℤ) :
    Function.Bijective (f.pullHet R i) :=
  local_qiso hf hp ht i

variable [EtCellPBC.{0}]

theorem local_ZMod (n : ℕ) [NeZero n] (i : ℤ) :
    Function.Bijective (f.pullHet (ZMod n) i) :=
  local_Het hf hp (R := ZMod n) isOfFinAddOrder_of_finite i

theorem local_ETZ (p : ℕ) [Fact p.Prime] (i : ℤ) :
    Function.Bijective (f.pullETZ p i) :=
  (f.pullEtTower p i).lim_bijective fun n => local_ZMod hf hp (p^n) i

theorem local_ET (p : ℕ) [Fact p.Prime] (i : ℤ) :
    Function.Bijective (f.pullET p i) :=
  (f.pullEtTower p i).rat_bijective fun n => local_ZMod hf hp (p^n) i

end EtCellPBC

namespace EtCellPBC

/-- Use the chart from `spread` with a different model of the cell on that chart. -/
theorem on_chart {T Y X : Scheme.{0}} {A : Cell (SFT T)}
    {B : Cell (SFT X)} {C : Cell (SFT Y)}
    {g : Y ⟶ T} {y : X ⟶ Y} {x : X ⟶ T} (e : y ≫ g = x)
    {f : Along B A x} {k : Along B C y} (h : Along C A g)
    (he : k.base ≫ h.base = f.base)
    {R : Type u} [Ring R] {n : ℤ} (a : (A.bch g).Het R n)
    {b : B.Het R n} (ha : ((isCart_bc A g).lift f y e).pullHet R n a = b) :
    ∃ c, k.pullHet R n c = b := by
  let r := (isCart_bc A g).lift h (𝟙 Y) (Category.id_comp _)
  have : k.comp' r y (Category.comp_id _) = (isCart_bc A g).lift f y e :=
    (isCart_bc A g).hom_ext (by simp [r, he])
  refine ⟨r.pullHet R n a, ?_⟩
  rwa [← LinearMap.comp_apply, ← Along.pullHet_comp' _ _ _ _ (Category.comp_id _), this]

end EtCellPBC

end OAI.NumberTheory.Transcendence
