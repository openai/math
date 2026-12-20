module

public import OAI.NumberTheory.ShaAV.PV.Product
public import OAI.NumberTheory.ShaFiniteness.Green.Galois
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Classical abelian varieties in projective coordinates

This file introduces an abelian variety (`AV`) in the setting of classical
projective varieties (`PV`) over the ambient ℂ. We use *all* field
automorphisms over the base; `Defined` expresses that coordinate conjugation
gives a Galois action on points (respecting the group law in the AV case).
-/

@[expose] public section
noncomputable section

namespace SAV

open OAI.NumberTheory.ShaFiniteness

/-- An irreducible projective variety with a commutative group structure
whose addition and negation are regular. -/
structure AV extends PV where
  [add : AddCommGroup toPV]
  irred : toPV.Irred
  reg_add : PV.Reg (toPV.prod toPV) toPV fun x => x.1 + x.2
  reg_neg : PV.Reg toPV toPV fun x => -x

attribute [instance] AV.add

instance : Coe AV PV := ⟨AV.toPV⟩
instance : CoeSort AV Type := ⟨fun X => X.pts⟩

namespace PV

variable (X : PV)

open Classical in
/-- Coordinate conjugation; return the input point if the result lies
outside the variety (we use it only when this doesn't happen). -/
def act (g : AutC) (x : X) : X :=
  if h : ∃ y, X.coord y = g ∘ X.coord x then h.choose else x

/-- Stability under `g` and its inverse. -/
structure Stable (g : AutC) : Prop where
  coord_act (x : X) (i : X.ι) : X.coord (X.act g x) i = g (X.coord x i)
  coord_act_inv (x : X) (i : X.ι) : X.coord (X.act g⁻¹ x) i = g⁻¹ (X.coord x i)

def Defined (F : Amb) : Prop :=
  ∀ ⦃g : AutC⦄, Fixes g F → X.Stable g

/-- Rationality of a point. -/
def Rat (F : Amb) (x : X) : Prop :=
  ∀ i, X.coord x i ∈ F

end PV

namespace AV

variable (X : AV)

structure Stable (g : AutC) : Prop extends X.toPV.Stable g where
  act_add (x y : X) : X.act g (x+y) = X.act g x + X.act g y

def Defined (F : Amb) : Prop :=
  ∀ ⦃g : AutC⦄, Fixes g F → X.Stable g

class Algebraic : Prop where
  exists_defined : ∃ F : Amb, NumberField F ∧ X.Defined F

end AV

variable {F K : Amb} {g h : AutC}

namespace PV

variable {X : PV} {x : X}

theorem act_eq {y : X} (h : X.coord y = g ∘ X.coord x) : X.act g x = y := by
  unfold act
  split
  · rename_i e
    exact X.coord_injective (e.choose_spec.trans h.symm)
  · rename_i he
    exact (he ⟨_,h⟩).elim

theorem stable_of_exists
    (h : ∀ x, ∃ y, X.coord y = g ∘ X.coord x)
    (h' : ∀ x, ∃ y, X.coord y = (g⁻¹ : AutC) ∘ X.coord x) : X.Stable g where
  coord_act x i := by obtain ⟨y,e⟩ := h x; rw [act_eq e, e]; rfl
  coord_act_inv x i := by obtain ⟨y,e⟩ := h' x; rw [act_eq e, e]; rfl

theorem defined_of_exists
    (h : ∀ g : AutC, Fixes g F → ∀ x, ∃ y, X.coord y = g ∘ X.coord x) : X.Defined F :=
  fun _ hg => stable_of_exists (h _ hg) (h _ hg.inv)

@[simp] theorem act_one (X : PV) (x : X) : X.act 1 x = x := act_eq rfl

theorem Stable.mul (hg : X.Stable g) (hh : X.Stable h) : X.Stable (g*h) := by
  apply stable_of_exists
  · exact fun x => ⟨X.act g (X.act h x),
      funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl⟩
  · rw [mul_inv_rev]
    exact fun x => ⟨X.act h⁻¹ (X.act g⁻¹ x),
      funext fun i => by rw [hh.coord_act_inv, hg.coord_act_inv]; rfl⟩

theorem Stable.inv (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨hg.coord_act_inv, by simpa only [inv_inv] using hg.coord_act⟩

theorem Stable.act_mul (hg : X.Stable g) (hh : X.Stable h) (x : X) :
    X.act (g*h) x = X.act g (X.act h x) :=
  act_eq (funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl)

theorem Stable.act_inv_act (hg : X.Stable g) (x : X) :
    X.act g⁻¹ (X.act g x) = x := by
  rw [← hg.inv.act_mul hg, inv_mul_cancel, act_one]

theorem Stable.act_act_inv (hg : X.Stable g) (x : X) :
    X.act g (X.act g⁻¹ x) = x := by
  rw [← hg.act_mul hg.inv, mul_inv_cancel, act_one]

theorem Stable.bijective (hg : X.Stable g) : Function.Bijective (X.act g) :=
  (Equiv.mk _ _ hg.act_inv_act hg.act_act_inv).bijective

theorem Stable.surjective (hg : X.Stable g) : Function.Surjective (X.act g) :=
  hg.bijective.surjective

theorem Defined.mono (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (hg.mono hFK)

theorem Rat.mono (hx : X.Rat F x) (hFK : F ≤ K) : X.Rat K x :=
  fun i => hFK (hx i)

theorem Rat.act (hx : X.Rat F x) (hg : Fixes g F) : X.act g x = x :=
  act_eq (funext fun i => (hg _ (hx i)).symm)

theorem Defined.rat_iff (h : X.Defined F) : X.Rat F x ↔ ∀ g, Fixes g F → X.act g x = x := by
  refine ⟨fun hx _ hg => hx.act hg, fun hx i => mem_iff_fixed.mpr fun g hg => ?_⟩
  rw [← (h hg).coord_act, hx g hg]

end PV

namespace AV

variable {X : AV}

theorem Stable.act_mul (hg : X.Stable g) (hh : X.Stable h) (x : X) :
    X.act (g*h) x = X.act g (X.act h x) :=
  hg.toStable.act_mul hh.toStable x

theorem Stable.act_zero (hg : X.Stable g) : X.act g 0 = 0 :=
  add_left_cancel (show X.act g 0 + _ = _ from by rw [← hg.act_add, add_zero, add_zero])

def Stable.actEquiv (hg : X.Stable g) : X ≃+ X where
  toFun := X.act g
  invFun := X.act g⁻¹
  left_inv := hg.act_inv_act
  right_inv := hg.act_act_inv
  map_add' := hg.act_add

@[simp] theorem Stable.actEquiv_apply (hg : X.Stable g) (x : X) :
    hg.actEquiv x = X.act g x := rfl

theorem Stable.act_neg (hg : X.Stable g) (x : X) :
    X.act g (-x) = -X.act g x :=
  map_neg hg.actEquiv x

theorem Stable.act_sub (hg : X.Stable g) (x y : X) :
    X.act g (x - y) = X.act g x - X.act g y :=
  map_sub hg.actEquiv x y

theorem Stable.act_nsmul (hg : X.Stable g) (n : ℕ) (x : X) :
    X.act g (n • x) = n • X.act g x :=
  map_nsmul hg.actEquiv n x

theorem Stable.act_zsmul (hg : X.Stable g) (n : ℤ) (x : X) :
    X.act g (n • x) = n • X.act g x :=
  map_zsmul hg.actEquiv n x

theorem Stable.mul (hg : X.Stable g) (hh : X.Stable h) : X.Stable (g*h) :=
  ⟨hg.toStable.mul hh.toStable, fun x y => by
    rw [hg.act_mul hh, hg.act_mul hh, hg.act_mul hh, hh.act_add, hg.act_add]⟩

theorem Stable.inv (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨hg.toStable.inv, map_add hg.actEquiv.symm⟩

theorem Defined.mono (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (hg.mono hFK)

theorem Defined.pv (h : X.Defined F) : X.toPV.Defined F :=
  fun _ hg => (h hg).toStable

variable {x y : X}

theorem Defined.rat_iff (h : X.Defined F) :
    X.Rat F x ↔ ∀ g, Fixes g F → X.act g x = x :=
  h.pv.rat_iff

theorem Defined.rat_zero (h : X.Defined F) : X.Rat F 0 :=
  h.rat_iff.mpr fun _ hg => (h hg).act_zero

theorem Defined.rat_add (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.Rat F (x+y) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_add, hx.act hg, hy.act hg]

theorem Defined.rat_neg (h : X.Defined F) (hx : X.Rat F x) : X.Rat F (-x) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_neg, hx.act hg]

theorem Defined.rat_sub (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.Rat F (x-y) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_sub, hx.act hg, hy.act hg]

theorem Defined.rat_nsmul (h : X.Defined F) (n : ℕ) (hx : X.Rat F x) :
    X.Rat F (n • x) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_nsmul, hx.act hg]

theorem Defined.algebraic (h : X.Defined F) [NumberField F] : X.Algebraic :=
  ⟨F, inferInstance, h⟩

end AV

theorem PV.Defined.up {X : AV} (hp : X.toPV.Defined F)
    (hadd : ∀ g, Fixes g F → ∀ x y, X.act g (x+y) = X.act g x + X.act g y) :
    X.Defined F :=
  fun g hg => ⟨hp hg, hadd g hg⟩

end SAV
