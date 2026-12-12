module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIShafarevich
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Arith.Local.Pointed
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI
open Arith Arith.Local

variable {K : IntermediateField ℚ ℂ} [NumberField K]

namespace Fiber

variable (Y : SchFT K)

abbrev bar : SchFT qbar :=
  Y.baseChange (Sp.map (inclQbar K).toRingHom)

abbrev cart : SFT.Cart (Sp.map (inclQbar K).toRingHom) (bar Y) Y := Y.cart _

lemma fixed (σ : GK K) :
    Sp.map σ.val.toRingHom ≫ Sp.map (inclQbar K).toRingHom =
      Sp.map (inclQbar K).toRingHom := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext (apply_inclQbar K σ))

/-- Galois element acting on geometric fiber scheme (contravariant). -/
def act (σ : GK K) : (bar Y).X ⟶ (bar Y).X :=
  (cart Y).pb.lift (cart Y).hom ((bar Y).π ≫ Sp.map σ.val.toRingHom)
    (by rw [(cart Y).over, Category.assoc, fixed])

@[reassoc (attr := simp)]
lemma act_cart (σ : GK K) : act Y σ ≫ (cart Y).hom = (cart Y).hom :=
  (cart Y).pb.lift_fst ..

@[reassoc (attr := simp)]
lemma act_π (σ : GK K) : act Y σ ≫ (bar Y).π = (bar Y).π ≫ Sp.map σ.val.toRingHom :=
  (cart Y).pb.lift_snd ..

variable (ℓ : Nat.Primes) (m : ℤ)

/-- Galois element acting on ℓ-adic cohomology by pullback. -/
def rho (σ : GK K) : Module.End ℚ_[ℓ] (Et.cohomQ (bar Y).X ℓ m) :=
  Et.pullQ ℓ m (act Y σ)

end Fiber

/-- Unramified at v in degree m. -/
def Unramified (Y : SchFT K) (ℓ : Nat.Primes) (m : ℤ) (v : FinPlace K) : Prop :=
  ∀ σ ∈ inertiaGroup v, Fiber.rho Y ℓ m σ = LinearMap.id

/-- Second assertion of cor:H-CI (no need even to require S contain
places over ℓ). -/
def Cohomological : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (P : Format), 0 < P.m → ¬ P.Exceptional →
    ∀ (ℓ : Nat.Primes) (S : Set (FinPlace K)), S.Finite →
      P.FiniteClasses (fun f => f.Good ∧ ∀ v ∉ S, Unramified f.scheme ℓ P.m v)

/-- Paper 1, cor:H-CI. -/
def CompleteIntersections : Prop :=
  (∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (P : Format), 0 < P.m → P.Shafarevich K)
  ∧ Cohomological

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
