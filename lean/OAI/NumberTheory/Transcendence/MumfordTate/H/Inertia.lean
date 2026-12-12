module

public import OAI.NumberTheory.Transcendence.Arith.Local.Action
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEtLisse

/-!
# Trivial action of inertia

Helpers to apply smooth proper specialization to ℓ-adic cohomology
of cells on a base with good reduction at p.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell.Along

variable {S T U : Scheme.{0}} {A : Cell (SFT S)}
  {B : Cell (SFT T)} {C : Cell (SFT U)}
  {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
  {f : Along A B u} {g : Along B C v} {h : Along A C w}

variable (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ)

namespace IsCart

lemma pullET_act_lift (hg : g.IsCart) (hh : h.IsCart)
    (u : S ⟶ T) (e : u ≫ v = w)
    {σ : S ⟶ S} {τ : T ⟶ T} (he : σ ≫ u = u ≫ τ)
    (hσ : σ ≫ w = w) (hτ : τ ≫ v = v) (x) :
    (hh.act σ hσ).pullET ℓ i ((hg.lift h u e).pullET ℓ i x) =
      (hg.lift h u e).pullET ℓ i ((hg.act τ hτ).pullET ℓ i x) := by
  have eq : (hh.act σ hσ).comp' (hg.lift h u e) _ he =
      (hg.lift h u e).comp (hg.act τ hτ) := hg.hom_ext (by simp)
  simpa using LinearMap.congr_fun (congrArg (fun a => a.pullET ℓ i) eq) x

lemma pullET_act_id_iff (hg : g.IsCart) (hh : h.IsCart)
    (u : S ⟶ T) (e : u ≫ v = w)
    (hb : Function.Bijective ((hg.lift h u e).pullET ℓ i))
    {σ : S ⟶ S} {τ : T ⟶ T} (he : σ ≫ u = u ≫ τ)
    (hσ : σ ≫ w = w) (hτ : τ ≫ v = v) :
    (hh.act σ hσ).pullET ℓ i = LinearMap.id ↔
      (hg.act τ hτ).pullET ℓ i = LinearMap.id := by
  constructor
  · intro k
    refine LinearMap.ext fun x => hb.1 ?_
    rw [← hg.pullET_act_lift _ _ hh u e he hσ, k]
    rfl
  · intro k
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := hb.2 x
    rw [hg.pullET_act_lift _ _ hh u e he hσ hτ, k]
    rfl

lemma act_comp_right (hf : f.IsCart) (hg : g.IsCart)
    (e : u ≫ v = w) {σ : S ⟶ S} (hσ : σ ≫ u = u) (hσ' : σ ≫ w = w) :
    (hf.comp' hg _ e).act σ hσ' = hf.act σ hσ :=
  (hf.comp' hg _ e).hom_ext (by rw [act_base]; simp)

lemma act_lift (hg : g.IsCart) (hh : h.IsCart)
    (u : S ⟶ T) (e : u ≫ v = w)
    {σ : S ⟶ S} (hσ : σ ≫ u = u) (hσ' : σ ≫ w = w) :
    (hg.isCart_lift hh u e).act σ hσ = hh.act σ hσ' := by
  apply hh.hom_ext
  rw [hh.act_base]
  rw [← hg.lift_base h u e, act_base_assoc]

variable [EtCellPBC.{0}] [SmoothGeneric]

lemma smoothFiber_ET
    {R : Type} [CommRing R] [StrictHenselian R]
    {K : Type} [Field K] [IsAlgClosed K]
    {A : Cell (SchFT K)} {B : Cell (SchFT R)}
    {u : Sp K ⟶ Sp R} {f : Along A B u} (hf : f.IsCart)
    (hℓ : IsUnit (ℓ : R))
    (hp : ∀ j, IsProper (B.X j).π) (hs : ∀ j, Smooth (B.X j).π) :
    Function.Bijective (f.pullET ℓ i) :=
  (f.pullEtTower ℓ i).rat_bijective fun n =>
    hf.smoothFiber hp hs (ℓ^n) (by simpa using hℓ.pow n) i

open Arith.Local

variable {p : ℕ} [Fact p.Prime]

/-- For a smooth proper cell, inertia acts trivially on ℓ-adic cohomology
of the geometric fiber at an inertia-fixed integral point. It suffices the
integral point is fixed by the given inertia element. -/
lemma pullET_act_inertia {B : Cell (SchFT (Qpbar p))}
    (hp : ∀ j, IsProper (C.X j).π) (hs : ∀ j, Smooth (C.X j).π)
    {x : Sp (Qpbar p) ⟶ U} {g : Along B C x} (hg : g.IsCart)
    {σ : GQp p} (hi : σ ∈ inertia p) (hne : p ≠ ℓ)
    (hx : Sp.map σ.toRingHom ≫ x = x)
    (y : Sp (integers (Qpbar p)) ⟶ U)
    (hy : Sp.map (MulSemiringAction.toRingHom _ _ σ) ≫ y = y)
    (e : Sp.map (algebraMap (integers (Qpbar p)) (Qpbar p)) ≫ y = x) :
    (hg.act _ hx).pullET ℓ i = LinearMap.id := by
  let R := integers (Qpbar p)
  have : IsAlgClosed (IsLocalRing.ResidueField R) := inferInstanceAs (IsAlgClosed (res (Qpbar p)))
  have : StrictHenselian R := ⟨inferInstance⟩
  have hu : IsUnit (ℓ : R) := by
    apply isUnit_of_map_unit (f := IsLocalRing.residue R)
    rw [map_natCast, isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff _ p,
      Nat.prime_dvd_prime_iff_eq Fact.out Fact.out]
    exact hne

  have p' (j) : IsProper ((C.bch y).X j).π :=
    MorphismProperty.of_isPullback ((C.X j).cart y).pb (hp j)
  have s' (j) : Smooth ((C.bch y).X j).π :=
    MorphismProperty.of_isPullback ((C.X j).cart y).pb (hs j)
  have hb := C.isCart_bc y
  rw [hb.pullET_act_id_iff _ _ hg _ e
    ((hb.isCart_lift hg _ e).smoothFiber_ET _ _ hu p' s') (by rw [← Sp.map_comp, ← Sp.map_comp]; rfl)
    hx hy]
  let π := Sp.map (IsLocalRing.residue R)
  have hc := C.isCart_bc (π ≫ y)
  have he : 𝟙 _ ≫ π = π ≫ Sp.map (MulSemiringAction.toRingHom _ R σ) := by
    rw [Category.id_comp, ← Sp.map_comp]
    refine congrArg Sp.map (RingHom.ext fun a => ?_)
    exact ((IsLocalRing.ResidueField.residue_smul _ σ a).trans (mem_inertia.mp hi _)).symm
  rw [← hb.pullET_act_id_iff _ _ hc π rfl
    ((hb.isCart_lift hc π rfl).smoothFiber_ET _ _ hu p' s') he (Category.id_comp _)]
  simp [act_id]

lemma pullET_act_inertia_ring {B : Cell (SchFT (Qpbar p))}
    {R : Type} [CommRing R] {C : Cell (SchFT R)}
    (hp : ∀ j, IsProper (C.X j).π) (hs : ∀ j, Smooth (C.X j).π)
    {x : R →+* Qpbar p} {g : Along B C (Sp.map x)} (hg : g.IsCart)
    {σ : GQp p} (hi : σ ∈ inertia p) (hne : p ≠ ℓ)
    (hσ : ∀ a, σ (x a) = x a) (h : ∀ a, ‖x a‖ ≤ 1)
    (hx : Sp.map σ.toRingHom ≫ Sp.map x = Sp.map x) :
    (hg.act _ hx).pullET ℓ i = LinearMap.id := by
  let y := Sp.map (x.codRestrict (integers (Qpbar p)) (fun _ => h _))
  refine hg.pullET_act_inertia _ _ hp hs hi hne hx y ?_ ?_
  · dsimp only [y]
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun a => Subtype.ext (hσ a))
  · dsimp only [y]
    rw [← Sp.map_comp]
    rfl

/-- Unramified given a smooth proper model. Diagram:

* `C` over `R` model;
* `Y` over `K` target;
* both pulled back to `Z` over `L`;
* Ω geometric point of K where we want trivial action,
  from inertia element fixing L. -/
lemma pullET_act_model
    {R L K Ω : Type} [CommRing R] [CommRing L] [CommRing K] [Field Ω] [IsAlgClosed Ω]
    {C : Cell (SchFT R)} {Y : Cell (SchFT K)} {Z : Cell (SchFT L)}
    {a : K →+* L} {b : R →+* L} {c : K →+* Ω}
    {f : Along Z Y (Sp.map a)} (hf : f.IsCart)
    {g : Along Z C (Sp.map b)} (hg : g.IsCart)
    (hp : ∀ j, IsProper (C.X j).π) (hs : ∀ j, Smooth (C.X j).π)
    (hY : ∀ j, IsProper (Y.X j).π)
    (φ : L →+* Qpbar p) (ι : Ω →+* Qpbar p)
    (he : ∀ t, ι (c t) = φ (a t))
    (hint : ∀ t, ‖φ (b t)‖ ≤ 1)
    {σ : GQp p} (hi : σ ∈ inertia p) (hne : p ≠ ℓ)
    (fix : ∀ t, σ (φ t) = φ t)
    {τ : Ω →+* Ω} (hτ : ∀ t, σ (ι t) = ι (τ t))
    (hx : Sp.map τ ≫ Sp.map c = Sp.map c) :
    ((Y.isCart_bc _).act _ hx).pullET ℓ i = LinearMap.id := by
  let s := Sp.map σ.toRingHom
  have e : Sp.map ι ≫ Sp.map c = Sp.map φ ≫ Sp.map a := by
    rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext he)
  have t : s ≫ Sp.map ι = Sp.map ι ≫ Sp.map τ := by
    rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext hτ)
  have l : s ≫ Sp.map φ = Sp.map φ := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fix)
  have la : s ≫ Sp.map φ ≫ Sp.map a = Sp.map φ ≫ Sp.map a := by rw [← Category.assoc, l]
  have lb : s ≫ Sp.map (φ.comp b) = Sp.map (φ.comp b) := by
    rw [Sp.map_comp, ← Category.assoc, l]

  have hf₀ := Z.isCart_bc (Sp.map φ)
  have hf' := hf₀.comp' hf _ rfl
  have hc := Y.isCart_bc (Sp.map c)
  have hb := EtCellPBC.local_ET (hc.isCart_lift hf' (Sp.map ι) e)
    (fun j => MorphismProperty.of_isPullback ((Y.X j).cart (Sp.map c)).pb (hY j)) ℓ i
  rw [← hc.pullET_act_id_iff _ _ hf' _ e hb t la hx, hf₀.act_comp_right hf rfl l,
      ← hf₀.act_comp_right hg (Sp.map_comp _ _).symm l lb]
  exact pullET_act_inertia_ring _ _ hp hs (hf₀.comp' hg _ (Sp.map_comp _ _).symm) hi hne (fun _ => fix _) hint lb

end IsCart
end OAI.NumberTheory.Transcendence.Cell.Along
