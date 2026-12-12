module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Integration
public import OAI.NumberTheory.Transcendence.Geo.Deligne.ExtendExact
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Integrators for valuation descent

* Cell cohomology (simple complex over a cell).
* Precomposing with extension.
* Fiber of unit (comparison to extension). Useful trick: if cell integrals
  are mixed Hodge structures, so is this fiber. If unfiltered descent is
  known, acyclicity of the fiber implies acyclicity on filtration levels,
  i.e., filtered descent!
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite Function AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne.Integrator

open Cx (NatX)

variable {J : Type*} [Category* J]


@[implicit_reducible] def cell (X : Cell J) : Integrator Jᵒᵖ where
  obj P := X.coh P
  map f := X.cohNat f
  map_id := X.cohNat_id
  map_comp := X.cohNat_comp
  map_add := X.cohNat_add
  qiso h := X.qiso_cohNat fun _ => h _
  exact h := X.shortExact_cohNat fun _ => h _
  bounded n := by
    obtain ⟨k,hk⟩ := (Set.finite_range X.deg).bddBelow
    refine ⟨n+1-k, fun f h => h_bounded _ n (fun j hj => ?_)⟩
    have b (i) := h (op (X.X i)) (j - X.deg i)
      (sub_le_sub hj (hk ⟨i,rfl⟩))
    exact ⟨X.inj_cohNat f (fun i => (b i).1), X.surj_cohNat f (fun i => (b i).2)⟩

attribute [local irreducible] extend extendMap unit

universe u v

variable {K : Type} [Field K]

@[implicit_reducible] def extended (I : Integrator.{max 1 u,v} (SchFT K)ᵒᵖ) :
    Integrator.{u,v} (SNC K)ᵒᵖ where
  obj P := I.obj (extend P)
  map f := I.map (extendMap f)
  map_id _ := by rw [extendMap_id, I.map_id]
  map_comp _ _ := by rw [extendMap_comp, I.map_comp]
  map_add _ _ := by rw [extendMap_add, I.map_add]
  qiso h := I.qiso (extendMap_qiso h)
  exact h := I.exact (extendMap_shortExact h)
  bounded n := (I.bounded n).imp fun _ k _ _ _ h =>
    k _ (fun X j hj => extendMap_bijective _ (fun W i hi => h W i (hi.trans hj)) X)

variable {P Q : (SNC K)ᵒᵖ ⥤ Cx} (W : SNC K)

private lemma square (f : NatX P Q) :
    ((unit Q).app (op W)).comp (f.app (op W)) =
      ((extendMap f).app (op W.U)).comp ((unit P).app (op W)) :=
  congrArg (fun u => NatX.app u (op W)) (unit_naturality f).symm

private lemma fiber_bij {X : Cx} {Y : Cx} {X' : Cx} {Y' : Cx}
    {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'} {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'}
    (e : g.comp a = b.comp f)
    (j) (ha : Bijective (a.f j)) (hb : Bijective (b.f (j-1))) :
    Bijective ((Cx.fiber.map a b e).f j) := by
  refine ⟨fun _ _ h => Cx.fiber.ext (ha.1 (congrArg Cx.fiber.fst h))
    (hb.1 (congrArg Cx.fiber.snd h)), fun z => ?_⟩
  obtain ⟨x,hx⟩ := ha.2 (Cx.fiber.fst z)
  obtain ⟨y,hy⟩ := hb.2 (Cx.fiber.snd z)
  exact ⟨Cx.fiber.mk x y,Cx.fiber.ext hx hy⟩

@[no_expose] def error : Integrator (SNC K)ᵒᵖ where
  obj P := Cx.fiber ((unit P).app (op W))
  map f := Cx.fiber.map _ _ (square W f)
  qiso h := Cx.fiber.qiso_map _ (h _) (extendMap_qiso h _)
  exact h := Cx.ShortExact.fiber_maps _ _ _ (square W _).symm (square W _).symm
    (h _) (extendMap_shortExact h _)
  bounded n := ⟨n+1, fun _ h => h_bounded _ n (fun j hj =>
    fiber_bij _ _ (h _ _ hj) (extendMap_bijective _ (fun _ _ _ => h _ _ (by omega)) _))⟩
  map_id _ := by ext <;> simp [extendMap_id] <;> rfl
  map_comp _ _ := by ext <;> simp [extendMap_comp] <;> rfl
  map_add _ _ := by ext <;> simp [extendMap_add] <;> rfl

lemma error_acyclic :
    ((error W).obj P).Acyclic ↔ ((unit P).app (op W)).Qiso :=
  Cx.fiber.acyclic_iff

end OAI.NumberTheory.Transcendence.Deligne.Integrator
