module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CISpec
public import OAI.NumberTheory.Transcendence.MumfordTate.H.TraceSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIExceptionSpec
import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob
public import OAI.NumberTheory.Transcendence.MumfordTate.H.Inertia

/-!
# Galois action for geometric fiber; top assembly

`Fiber.rhoHom`: pullback is a representation in ℓ-adic cohomology.
`unramified_iff`: unramifiedness equivalently for inertia group of any
pointing over the place.
`singleEquiv`: identifies with the action for a cell.
Then reduce to `Collision` given the family and étale inputs and the
exceptional-case reduction.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI
open Arith Arith.Local

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (Y : SchFT K) (ℓ : Nat.Primes) (m : ℤ)

namespace Fiber

lemma act_one : act Y 1 = 𝟙 _ := by
  refine (cart Y).pb.hom_ext (by simp) ?_
  rw [act_π, show ((1 : GK K).val).toRingHom = RingHom.id _ from rfl,
    Sp.map_id, Category.comp_id, Category.id_comp]

lemma act_mul (σ τ : GK K) : act Y (σ * τ) = act Y σ ≫ act Y τ := by
  refine (cart Y).pb.hom_ext (by simp) ?_
  rw [act_π, Category.assoc, act_π, act_π_assoc, ← Sp.map_comp]; rfl

def rhoHom : GK K →* Module.End ℚ_[ℓ] (Et.cohomQ (bar Y).X ℓ m) where
  toFun := rho Y ℓ m
  map_one' := by simp [rho, act_one]; rfl
  map_mul' σ τ := by simp [rho, act_mul]; rfl

@[simp] lemma rhoHom_apply (σ : GK K) : rhoHom Y ℓ m σ = rho Y ℓ m σ := by rfl

end Fiber

lemma unramified_iff {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    Unramified Y ℓ m (finPlace K ι) ↔ ∀ σ ∈ inertiaAt K ι, Fiber.rho Y ℓ m σ = LinearMap.id := by
  change inertiaGroup _ ≤ (Fiber.rhoHom Y ℓ m).ker ↔ inertiaAt K ι ≤ (Fiber.rhoHom Y ℓ m).ker
  exact inertiaGroup_le_normal ..

namespace Fiber
open Cell Deep

private def liftMap : single (bar Y) ≅ CellGal.bar (single Y) :=
  (mapSingleIso (SFT.baseChangeFunctor (Sp.map (inclQbar K).toRingHom)) Y).symm

private lemma act_comm (σ : GK K) :
    (Along.single _ (act Y σ) (act_π Y σ)).Comm (CellGal.act _ σ)
      (liftMap Y).hom (liftMap Y).hom := by
  have h : (Along.singleCart (cart Y)).Comm ((single Y).bc (Sp.map (inclQbar K).toRingHom))
      (liftMap Y).hom (𝟙 _) := by
    simpa [Along.Comm] using! (Along.singleCart_bc Y (Sp.map (inclQbar K).toRingHom)).symm
  have hx := h.act (Along.isCart_singleCart _) (isCart_bc ..) _ (fixed σ)
  rw [Along.act_singleCart] at hx
  exact hx

/-- ℓ-adic cohomology of geometric fiber of single cell identifies with
the ordinary scheme construction. -/
def singleEquiv : (CellGal.bar (single Y)).ET ℓ m ≃ₗ[ℚ_[ℓ]] Et.cohomQ (bar Y).X ℓ m :=
  (LinearEquiv.ofBijective _
    (pullETX_bijective_of_isIso (SFT.forget _) ℓ m (liftMap Y).hom)).trans
    (singleETX (SFT.forget _) ℓ m (bar Y))

private lemma square {A B C D : ATower.{1} ℓ} {a : A.Hom B} {b : B.Hom D}
    {c : A.Hom C} {d : C.Hom D} (h : b.comp a = d.comp c) (x) :
    b.rat (a.rat x) = d.rat (c.rat x) := by
  simp only [← LinearMap.comp_apply, ← ATower.Hom.comp_rat, h]

lemma singleEquiv_rho (σ : GK K) (x) :
    singleEquiv Y ℓ m (CellGal.rho (single Y) ℓ m σ x) =
      rho Y ℓ m σ (singleEquiv Y ℓ m x) := by
  have h := square ℓ ((act_comm Y σ).pullEtTower ℓ m) x
  have h' := Along.singleEtTowerX_pullEtTower ℓ m _ (act_π Y σ)
  exact (congrArg (singleEtTowerX (SFT.forget _) ℓ m (bar Y)).rat h).trans
    (square ℓ h' _)

lemma rho_id_iff (σ : GK K) :
    rho Y ℓ m σ = LinearMap.id ↔ CellGal.rho (single Y) ℓ m σ = LinearMap.id := by
  constructor
  · intro h
    refine LinearMap.ext fun x => (singleEquiv Y ℓ m).injective ?_
    rw [singleEquiv_rho, h]
    rfl
  · intro h
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := (singleEquiv Y ℓ m).surjective x
    rw [← singleEquiv_rho, h]
    rfl

end Fiber
end OAI.NumberTheory.Transcendence.MumfordTate.H.CI

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI
open Arith Arith.Local Filter

/-! ## Top reductions -/

variable {K : IntermediateField ℚ ℂ} [NumberField K] {P : Format}

/-- Finite inertia and trace constraint (here we ask inertia acts trivially). -/
@[expose] def HoldsAt (f : ℕ → Eqns P K) (ℓ p : Nat.Primes) (ι : qbar →+* Qpbar p) : Prop :=
  let r k := CellGal.rho (Cell.single (f k).scheme) ℓ P.m
  (∀ k, ∀ σ ∈ inertiaAt K ι, r k σ = LinearMap.id) ∧
    ∀ σ, IsGeoFrobK K ι σ →
      (Set.range fun k => LinearMap.trace _ _ (r k σ)).Finite

structure Format.Regular (P : Format) : Prop where
  m_pos : 0 < P.m
  r_pos : 0 < P.r
  not_exceptional : ¬ P.Exceptional

/-- Main case: sequence of smooth complete intersections of nonexceptional
nonempty type. No good reduction assumption; inertia and trace constraint
at almost every p suffices. -/
class Collision : Prop where
  exists_equiv {K : IntermediateField ℚ ℂ} [NumberField K]
    {P : Format} (hP : P.Regular)
    (f : ℕ → Eqns P K) (hf : ∀ k, (f k).Good)
    (ℓ : Nat.Primes) (arith : ∀ᶠ p in cofinite, ∀ ι, HoldsAt f ℓ p ι) :
    ∃ i j, i < j ∧ (f i).ProjEquiv (f j)

/-- Finitely many families suffice (possibly one).
No compatibility with parameterization by equations needed here. -/
class InFamily : Prop where
  cover (K : IntermediateField ℚ ℂ) [NumberField K] (P : Format) (hP : P.Regular) :
    ∃ (I : Type) (_ : Finite I) (S : I → SchFT K) (X : ∀ i, SFT (S i).X),
      (∀ i, Smooth (S i).π) ∧ (∀ i, Smooth (X i).π) ∧ (∀ i, IsProper (X i).π) ∧
        ∀ f : Eqns P K, f.Good → ∃ (i : I) (s : Sp K ⟶ (S i).X),
          s ≫ (S i).π = 𝟙 _ ∧ Nonempty (SFT.Cart s f.scheme (X i))

theorem Cohomological.assemblyStep [Collision] [InFamily] [FamilyTraces] :
    Cohomological := by
  intro K _ P hm hne ℓ S hS
  rw [Format.finiteClasses_iff_seq]
  intro f hf
  by_cases hr : 0 < P.r
  swap
  · have h : f 0 = f 1 :=
      Eqns.ext fun i => False.elim (hr (Nat.zero_le i.val |>.trans_lt i.isLt))
    exact ⟨0, 1, Nat.zero_lt_one, h ▸ .refl _⟩
  have hP : P.Regular := ⟨hm, hr, hne⟩
  refine Collision.exists_equiv hP f (fun k => (hf k).1) ℓ ?_
  obtain ⟨I, _, B, X, bsm, xsm, xpr, mem⟩ := InFamily.cover K P hP

  have ftr := eventually_all.mpr (fun i => FamilyTraces.finite (B i) (X i) ℓ P.m)
  filter_upwards [(hS.image FinPlace.resPrime).eventually_cofinite_notMem, ftr] with p hp ht ι
  refine ⟨fun k σ hσ => ?_, fun σ fr => ?_⟩
  · have out : finPlace K ι ∉ S := fun h =>
      hp ⟨_, h, Subtype.ext (resPrime_finPlace K ι)⟩
    exact (Fiber.rho_id_iff ..).mp ((unramified_iff ..).mp ((hf k).2 _ out) σ hσ)
  · choose T hT using fun i => ht i ι σ fr
    refine (Set.finite_iUnion fun i => (T i).finite_toSet).subset ?_
    rintro _ ⟨k,rfl⟩
    obtain ⟨i, s, sec, ⟨c⟩⟩ := mem (f k) (hf k).1
    exact Set.mem_iUnion.mpr ⟨i, hT i s sec _ c⟩

/-- Application of smooth proper base change. -/
class UnramifiedGood : Prop where
  of_good {K : IntermediateField ℚ ℂ} [NumberField K]
    {P : Format} (f : Eqns P K) (v : FinPlace K) (h : f.GoodReduction v)
    (ℓ : Nat.Primes) (hne : v.resPrime ≠ ℓ) :
    Unramified f.scheme ℓ P.m v

theorem CompleteIntersections.assemblyStep [UnramifiedGood] [Exceptions] (h : Cohomological) :
    CompleteIntersections := by
  refine ⟨fun K _ => Exceptions.reduce ?_, h⟩
  intro P hm hne S hS
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine (h K P hm hne ℓ _ (hS.union (FinPlace.finite_resPrime K ℓ))).mono ?_
  rintro f ⟨hg, good⟩
  refine ⟨hg, fun v hv => UnramifiedGood.of_good f v ?_ ℓ ?_⟩
  · exact good v fun bad => hv (.inl bad)
  · exact fun eq => hv (.inr (congrArg Subtype.val eq))

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI

namespace OAI.NumberTheory.Transcendence.MumfordTate.H
open Arith Arith.Local Cell

namespace CellGal

/-- Smooth proper model over the completion implies trivial inertia
on ℓ-adic cohomology. -/
lemma rho_id_of_model [EtCellPBC.{0}] [SmoothGeneric]
    {K : IntermediateField ℚ ℂ} [NumberField K] {Y : Cell (SchFT K)}
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    {M : Cell (SchFT (integers (finPlace K ι).place.Completion))}
    {Z : Cell (SchFT (finPlace K ι).place.Completion)}
    {f : Along Z Y (Sp.map (algebraMap _ _))}
    {g : Along Z M (Sp.map (algebraMap _ _))}
    (hf : f.IsCart) (hg : g.IsCart)
    (hp : ∀ j, IsProper (M.X j).π) (hs : ∀ j, Smooth (M.X j).π)
    (hY : ∀ j, IsProper (Y.X j).π)
    (ℓ : Nat.Primes) (hne : p ≠ ℓ) (m : ℤ)
    (σ : GK K) (hσ : σ ∈ inertiaAt K ι) :
    rho Y ℓ m σ = LinearMap.id := by
  obtain ⟨σ, hσ, rfl⟩ := hσ
  let φ : (finPlace K ι).place.Completion →+* Qpbar p :=
    (localField K ι).val.toRingHom.comp (completionEquiv K ι).toRingHom
  refine hf.pullET_act_model ℓ m hg hp hs hY φ ι (fun t =>
      congrArg Subtype.val (completionEquiv_apply K ι t).symm)
    ?_ hσ hne ?_ (fun t => (resQ_apply ι _ _).symm) (CI.Fiber.fixed _)

  · exact fun t => (norm_completionEquiv K ι t.val).trans_le t.prop
  · exact fun t => (mem_localField K ι).mp (completionEquiv K ι t).prop _ σ.prop

end CellGal
namespace CI

private lemma goodAt [EtCellPBC.{0}] [SmoothGeneric]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    {P : Format} (f : Eqns P K) (h : f.GoodReduction (finPlace K ι))
    (ℓ : Nat.Primes) (hne : p ≠ ℓ) :
    Unramified f.scheme ℓ P.m (finPlace K ι) := by
  rw [unramified_iff]
  intro σ hσ
  rw [Fiber.rho_id_iff]
  obtain ⟨M, hm, _, e, _⟩ := h
  exact CellGal.rho_id_of_model ι
    (Along.isCart_singleCart (f.cart _ rfl))
    (Along.isCart_singleCart
      (((SFT.Cart.ofIso e).comp (M.cart _ rfl)).cast (Category.id_comp _)))
    (fun _ => inferInstanceAs (IsProper M.scheme.π))
    (fun _ => hm.smooth)
    (fun _ => inferInstanceAs (IsProper f.scheme.π))
    ℓ hne _ σ hσ

theorem UnramifiedGood.assemblyStep [EtCellPBC.{0}] [SmoothGeneric] :
    UnramifiedGood where
  of_good f v h ℓ hne := by
    have h' : f.GoodReduction (finPlace _ (pointAt v)) := by rwa [finPlace_pointAt]
    simpa using goodAt (pointAt v) f h' ℓ (fun e => hne (Subtype.ext e))

end CI
end OAI.NumberTheory.Transcendence.MumfordTate.H
