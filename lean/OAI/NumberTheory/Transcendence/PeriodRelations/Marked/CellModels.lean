module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.ModelTower
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.DeRhamFrame
public import OAI.NumberTheory.Transcendence.Geo.Spread.Along

public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Comparison
import OAI.NumberTheory.Transcendence.Deep.Frob.BaseChange

/-!
# Cell spreading

Spreading Cells, their arrows, and naive de Rham sections
from the function field to finite type models.
"Soft" refers to a Cell of smooth schemes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

open AlgebraicGeometry CategoryTheory Cell
open Filter OAI.NumberTheory.Transcendence.Spread

variable {k : Type} [Field k] [CharZero k]
variable {M P N : ModelQ k}
open ModelQ

namespace Fiber

variable {X : Cell (SchFT M)} {e : M ≤ N}
    (x' : Fiber X (into e)) (x : Fiber X M.inc)

/-- Base change between a higher stage and the generic fiber. -/
abbrev gen : Fiber x'.cell N.inc := x'.lift x N.inc rfl

@[reassoc]
lemma gen_base : (x'.gen x).π.base ≫ x'.π.base = x.π.base :=
  x'.cart.lift_base ..

end Fiber

namespace ModelQ
variable {X : Cell (SchFT M)} {Y : Cell (SchFT P)}

private lemma fp (X : Cell (SchFT M)) (j : X.ι) : IsFP (X.X j).π := by
  have : IsNoetherianRing M := Algebra.FiniteType.isNoetherianRing ℚ _
  exact IsFP.mk

theorem spread_cell [BasicFacts.{0}] [Nonempty (ModelQ k)]
    (U : Cell (SchFT k)) (p : MorphismProperty Scheme.{0}) [Spreads p]
    (h : ∀ j, p (U.X j).π) :
    ∀ᶠ M : ModelQ k in atTop, ∃ (X : Cell (SchFT M)) (a : Along U X (Sp.map M.inc)),
      a.IsCart ∧ ∀ j, p (X.X j).π := by
  have hu : ∀ j, IsFP (U.X j).π := fun _ => IsFP.mk
  filter_upwards [cell_descends (S := (tower k).spec) U hu p h]
  rintro M ⟨X,hX,⟨e⟩⟩
  exact ⟨X, ⟨e.hom⟩, e.isIso_hom, hX⟩

private lemma fixed {M Q : ModelQ k} (h : M ≤ Q) :
    FixedBase (tower k).spec (fun i : Scope Q =>
      (tower k).spec.map ((WithTop.coe_le_coe.mpr h).trans i.le)) := by
  intro i j e
  exact (tower k).spec.map_comp ..

theorem spread_along (x : Fiber X M.inc) (a : Along x.cell Y (Sp.map P.inc)) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (f : P ≤ N) (x' : Fiber X (into e)),
    ∃ g : Along x'.cell Y (Sp.map (into f)), (x'.gen x).π.base ≫ g.base = a.base := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨Q,i,j⟩ := exists_ge_ge M P
  let U := (fixed i).unifCell X (fp X)
  let y := Fiber.std X M.inc
  let b := x.cart.iso y.cart
  filter_upwards [((fixed j).desc_stage U Y (fp Y) (a.lcomp b.inv)).eventually,
    eventually_ge_atTop Q] with N hd k'
  intro e f x'
  let d := (⊥ : Scope N).up k'
  let y' := Fiber.std X (into e)
  let c := x'.cart.iso y'.cart
  let u : Along y.cell y'.cell (Sp.map N.inc) := U.stepAlong (show d ≤ ⊤ from le_top)
  have hu : u.base ≫ y'.π.base = y.π.base :=
    (fixed i).stepAlong_bc X _ _
  obtain ⟨g,hg⟩ := hd k'
  have H := congrArg Along.base hg
  erw [Along.comp'_base] at H
  clear hg hd
  change Along y'.cell Y (Sp.map (into f)) at g
  change u.base ≫ g.base = (a.lcomp b.inv).base at H
  refine ⟨g.lcomp c.hom, ?_⟩
  have t : (x'.gen x).π.rcomp c.hom = u.lcomp b.hom := by
    apply y'.cart.hom_ext
    rw [Along.rcomp_base, Along.lcomp_base, Category.assoc, Category.assoc,
      x'.cart.iso_hom_base, hu, x.cart.iso_hom_base, Fiber.gen_base]
  rw [Along.lcomp_base, ← Category.assoc, ← Along.rcomp_base, t, Along.lcomp_base,
    Category.assoc, H, ← Along.lcomp_base, Along.lcomp_lcomp, Iso.hom_inv_id, Along.lcomp_id]

theorem spread_map (x : Fiber X M.inc) (y : Fiber Y P.inc) (a : x.cell ⟶ y.cell) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (f : P ≤ N)
      (x' : Fiber X (into e)) (y' : Fiber Y (into f)),
    ∃ g : x'.cell ⟶ y'.cell, (x'.gen x).map (y'.gen y) g = a := by
  filter_upwards [spread_along x (y.π.lcomp a)]
  intro N h e f x' y'
  obtain ⟨l,hl⟩ := h e f x'
  let g := y'.cart.vertLift l
  refine ⟨g, y.cart.hom_ext_vert ?_⟩
  rw [← Along.lcomp_base _ a, ← hl, ← y'.gen_base,
    ((x'.gen x).comm (y'.gen y) g).base_assoc, y'.cart.vertLift_base]

/-! ## Generic localization -/

open scoped nonZeroDivisors

lemma flat (M : ModelQ k) : M.inc.Flat := by
  rw [show M.inc = algebraMap M k from rfl, RingHom.flat_algebraMap_iff]
  exact IsLocalization.flat k M⁰

lemma eventually_unit (x : M) (h : x ≠ 0) :
    ∀ᶠ N in atTop, ∀ e : M ≤ N, IsUnit (into e x) := by
  obtain ⟨P,i,h⟩ := M.exists_unit x h
  filter_upwards [eventually_ge_atTop P] with N j _
  exact h.map (into j)

lemma localization {L T : Type*} [AddCommGroup L] [AddCommGroup T]
    [Module M L] [Module k T] {f : L → T} (h : IsBC M.inc f) :
    (∀ y : T, ∃ (x : L) (s : M), s ≠ 0 ∧ f x = M.inc s • y) ∧
    (∀ x y, f x = f y → ∃ s : M, s ≠ 0 ∧ s • x = s • y) := by
  let l : L →ₗ[M] T := ⟨h.linearMap.toAddHom, h.map_smul⟩
  have : IsLocalizedModule M⁰ l :=
    (isLocalizedModule_iff_isBaseChange M⁰ k l).mpr (IsBC.isBaseChange h)
  constructor
  · intro y
    obtain ⟨⟨x,s⟩,e⟩ := IsLocalizedModule.surj M⁰ l y
    exact ⟨x,s,nonZeroDivisors.ne_zero s.property,e.symm⟩
  · intro x y e
    obtain ⟨s,e⟩ := IsLocalizedModule.exists_of_eq (S := M⁰) (f := l) e
    exact ⟨s,nonZeroDivisors.ne_zero s.property,e⟩

end ModelQ

open Geo LogFam

variable {X : Cell (SchFT M)} {i : ℤ}

namespace Fiber

lemma gen_pullN {e : M ≤ N}
    (x' : Fiber X (into e)) (x : Fiber X M.inc) (a : X.HN i) :
    (x'.gen x).π.pullN i (x'.π.pullN i a) = x.π.pullN i a := by
  rw [← x'.π.pullN_comp' _ M.inc (square N.inc (into e) rfl)]
  unfold gen lift
  rw [Along.IsCart.lift_comp']

lemma isBC_pullN [EvalFacts] (x : Fiber X M.inc) (i : ℤ) :
    IsBC M.inc (x.π.pullN i) :=
  x.cart.eval_isBC_pullN M.flat i

theorem spread_HN [EvalFacts] (x : Fiber X M.inc) (w : x.cell.HN i) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x' : Fiber X (into e)),
      ∃ w', (x'.gen x).π.pullN i w' = w := by
  obtain ⟨a,s,hs,h⟩ := (localization (x.isBC_pullN i)).1 w
  filter_upwards [eventually_unit s hs]
  intro N hu e x'
  obtain ⟨u,he⟩ := hu e
  refine ⟨(u⁻¹ : Nˣ).val • x'.π.pullN i a, ?_⟩
  rw [map_smulₛₗ, gen_pullN, h, smul_smul, ← inc_into e s, ← he, ← map_mul]
  simp

theorem spread_HN_eq [EvalFacts] (x : Fiber X M.inc) {a b : X.HN i}
    (h : x.π.pullN i a = x.π.pullN i b) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x' : Fiber X (into e)),
      x'.π.pullN i a = x'.π.pullN i b := by
  obtain ⟨s,hs,h⟩ := (localization (x.isBC_pullN i)).2 _ _ h
  filter_upwards [eventually_unit s hs]
  intro N hu e x'
  exact (hu e).smul_left_cancel.mp
    (by rw [← map_smulₛₗ, ← map_smulₛₗ, h])

end Fiber

/-! ## Smooth stages -/

variable {A B : Type} [CommRing A] [CommRing B]

def Soft (U : Cell (SchFT A)) : Prop :=
  ∀ j, Smooth (U.X j).π

namespace Soft
variable {U : Cell (SchFT A)}

lemma std (h : Soft U) (u : A →+* B) : Soft (Fiber.std U u).cell :=
  fun j => MorphismProperty.of_isPullback ((U.X j).cart _).pb (h j)

lemma fromN [DRComparison] (h : Soft U)
    {k : Type} [Field k] (s : k →+* ℂ) {t : A →+* k} (x : Fiber U t) (i : ℤ) :
    Function.Bijective (x.cell.fromN i) :=
  x.cart.qiso_dRunit_of_cart h s i

lemma spread [BasicFacts.{0}] [Nonempty (ModelQ k)]
    {V : Cell (SchFT k)} (h : Soft V) :
    ∀ᶠ M : ModelQ k in atTop, ∃ (X : Cell (SchFT M)) (x : Fiber X M.inc),
      x.cell = V ∧ Soft X := by
  filter_upwards [ModelQ.spread_cell V @Smooth h]
  rintro M ⟨X,a,ha,h⟩
  exact ⟨X, ⟨V,a,ha⟩, rfl, h⟩

end Soft

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
