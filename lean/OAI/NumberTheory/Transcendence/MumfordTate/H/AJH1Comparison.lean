module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJH1
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-!
# Continuous H¹ comparison

Comparison of `ContinuousH1` (continuous crossed homomorphisms modulo
coboundaries) with Mathlib's `continuousCohomology`.
-/

public noncomputable section

open CategoryTheory TopRep

namespace OAI.NumberTheory.Transcendence.ContinuousH1

universe u v
variable {R : Type*} [CommRing R] [TopologicalSpace R]

section
open TopModuleCat CategoryTheory.Limits

variable {N : Type*} [AddCommGroup N] [Module R N]

private def fromShort (S : ShortComplex (TopModuleCat R))
    (f : S.g.hom.ker →ₗ[R] N) (hs : Function.Surjective f)
    (hk : ∀ x, f x = 0 ↔ ∃ y, S.f.hom y = x.1) :
    S.homology ≃ₗ[R] N :=
  let d : S.X₁ ⟶ ker S.g := (isLimitKer S.g).lift (KernelFork.ofι S.f S.zero)
  let D : S.LeftHomologyData :=
    ⟨_, _, kerι S.g, cokerπ d, kerι_comp _, isLimitKer _, comp_cokerπ d, isColimitCoker d⟩
  have d_apply (y) : (d.hom y).1 = S.f.hom y := by
    have : d ≫ kerι S.g = S.f :=
      (isLimitKer S.g).fac (KernelFork.ofι S.f S.zero) WalkingParallelPair.zero
    exact ConcreteCategory.congr_hom this y
  have h : d.hom.range = f.ker :=
    Submodule.ext fun x => by
      rw [LinearMap.mem_ker, hk]
      exact exists_congr fun y => Subtype.ext_iff.trans (by rw [← d_apply]; rfl)
  (D.homologyIso.toContinuousLinearEquiv.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ h)).trans
    (f.quotKerEquivOfSurjective hs)

private def fromCycles (C : CochainComplex (TopModuleCat R) ℕ)
    (f : (C.d 1 2).hom.ker →ₗ[R] N) (hs : Function.Surjective f)
    (hk : ∀ x, f x = 0 ↔ ∃ y, (C.d 0 1).hom y = x.1) :
    C.homology 1 ≃ₗ[R] N :=
  (C.homologyIsoSc' 0 1 2 (by simp) (by simp)).toContinuousLinearEquiv.toLinearEquiv.trans
    (fromShort (C.sc' 0 1 2) f hs hk)
end

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : TopRep.{max u v} R G)

section
local notation "L" => V.homogeneousCochains
local notation "ρ" => ContRepresentation.toRepresentation R G V V.ρ

private lemma d0 (x : (L).X 0) (a b : G) :
    (((L).d 0 1).hom x).1 a b = x.1 b - x.1 a :=
  congrArg (fun f : C(G, C(G, V)) => f a b) (homogeneousCochains.d_apply V 0 x)

private lemma d1 (x : (L).X 1) (a b c : G) :
    (((L).d 1 2).hom x).1 a b c = x.1 b c - (x.1 a c - x.1 a b) :=
  congrArg (fun f : C(G, C(G, C(G, V))) => f a b c) (homogeneousCochains.d_apply V 1 x)

private lemma inv0 (x : (L).X 0) (g : G) :
    x.1 g = ρ g (x.1 1) := by
  have h : ρ g (x.1 (g⁻¹ * g)) = x.1 g :=
    congrArg (fun f : C(G, V) => f g) (x.2 g)
  rwa [eq_comm, ← inv_mul_cancel g]

private lemma inv1 (x : (L).X 1) (a b : G) :
    x.1 a (a * b) = ρ a (x.1 1 b) := by
  have h : ρ a (x.1 (a⁻¹ * a) (a⁻¹ * (a * b))) = x.1 a (a * b) :=
    congrArg (fun f : C(G, C(G, V)) => f a (a * b)) (x.2 a)
  simpa only [inv_mul_cancel, inv_mul_cancel_left] using h.symm

private lemma diff (x : ((L).d 1 2).hom.ker) (a b : G) :
    x.1.1 a b = x.1.1 1 b - x.1.1 1 a := by
  have hx : ((L).d 1 2).hom x.1 = 0 := x.2
  apply sub_eq_zero.mp
  rw [← d1, hx]
  rfl

variable [IsModuleTopology R V]

/-- Homogeneous to inhomogeneous cocycles. -/
private def toZ : ((L).d 1 2).hom.ker →ₗ[R] cocycles ρ where
  toFun x := ⟨x.1.1 1,
    MContinuous.iff.mpr (x.1.1 1).continuous, fun a b => by
      rw [← inv1 V x.1 a b, diff V x a, add_sub_cancel]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma toZ_surjective : Function.Surjective (toZ V) := by
  rintro ⟨d, hd, eq⟩
  let f : C(G, V) := ⟨d, MContinuous.iff.mp hd⟩
  let x : (L).X 1 := ⟨⟨fun a => f - ContinuousMap.const G (d a),
    continuous_const.sub (ContinuousMap.continuous_const'.comp f.continuous)⟩,
    fun g => ContinuousMap.ext fun a => ContinuousMap.ext fun b => by
      change ρ g (d (g⁻¹ * b) - d (g⁻¹ * a)) = d b - d a
      rw [map_sub, ← add_sub_add_left_eq_sub _ _ (d g), ← eq, ← eq,
        mul_inv_cancel_left, mul_inv_cancel_left]⟩
  have hx : ((L).d 1 2).hom x = 0 :=
    Subtype.ext (ContinuousMap.ext fun a => ContinuousMap.ext fun b =>
      ContinuousMap.ext fun c => by
        rw [d1]; exact sub_eq_zero.mpr (sub_sub_sub_cancel_right (d c) (d b) (d a)).symm)
  have h1 : d 1 = 0 := by simpa using eq 1 1
  exact ⟨⟨x, hx⟩, Subtype.ext (funext fun g => show d g - d 1 = d g by rw [h1, sub_zero])⟩

private lemma toZ_exact (x : ((L).d 1 2).hom.ker) :
    mk ρ (toZ V x) = 0 ↔ ∃ y, ((L).d 0 1).hom y = x.1 := by
  rw [mk_eq_zero]
  change (∃ v : V, ∀ g, x.1.1 1 g = ρ g v - v) ↔ _
  constructor
  · rintro ⟨v, hv⟩
    have E (g) : ρ g v = x.1.1 1 g + v := (eq_sub_iff_add_eq.mp (hv g)).symm
    have hc : Continuous (fun g => ρ g v) := by
      rw [funext E]
      exact (x.1.1 1).continuous.add continuous_const
    let y : (L).X 0 := ⟨⟨_, hc⟩, fun g => ContinuousMap.ext fun a => by
      change ρ g (ρ (g⁻¹ * a) v) = ρ a v
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]⟩
    exact ⟨y, Subtype.ext (ContinuousMap.ext fun a => ContinuousMap.ext fun b => by
      rw [d0, diff V x a b, hv, hv, sub_sub_sub_cancel_right]; rfl)⟩
  · rintro ⟨y, hy⟩
    exact ⟨y.1 1, fun g => by rw [← hy, d0, inv0 V y g]⟩

private def ofTopRep : continuousCohomology 1 V ≃ₗ[R] ContinuousH1 ρ :=
  fromCycles L (mk ρ ∘ₗ toZ V)
    ((mk_surjective _).comp (toZ_surjective V)) (toZ_exact V)

end

variable {M : Type (max u v)} [AddCommGroup M] [Module R M]

/-- `TopRep` endowing coefficients with the module topology. -/
@[expose] def topRep (ρ : Representation R G M) : TopRep R G :=
  letI := moduleTopology R M
  letI := IsModuleTopology.isTopologicalAddGroup R M
  TopRep.of (X := M) ⟨{
    toFun := fun g => ⟨ρ g, IsModuleTopology.continuous_of_linearMap (ρ g)⟩
    map_one' := ContinuousLinearMap.ext fun x => by change ρ 1 x = _; rw [map_one]; rfl
    map_mul' := fun a b => ContinuousLinearMap.ext fun x => by
      change ρ (a * b) x = _; rw [map_mul]; rfl
  }⟩

/--
The Mathlib group maps isomorphically onto `ContinuousH1` by the usual
passage on cocycles from homogeneous to inhomogeneous form.

No orbit-continuity assumption necessary for this comparison.
-/
def comparison (ρ : Representation R G M) :
    continuousCohomology 1 (topRep ρ) ≃ₗ[R] ContinuousH1 ρ :=
  haveI : IsModuleTopology R (topRep ρ) := ⟨rfl⟩
  ofTopRep (topRep ρ)

end OAI.NumberTheory.Transcendence.ContinuousH1
