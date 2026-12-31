module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LamplightAperture
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chart

/-!
# Horizontal prices on cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Lab

namespace Ordnance

variable {R : Roster} {S : Shape R} (A : Ordnance S)

/-- Horizontal prices available on a basis (upward among geometric cells).
Restriction to rigs gives a chart book. -/
structure Edition (σ : Type) where
  ok {O} : A.Cell O → Prop
  price {O} (X : A.Cell O) : (σ → ℝ) →ₗ[ℝ] EPicR X.farm.special.gd

variable {σ τ : Type}

def chamber (d : Dial S σ) : A.Edition σ where
  ok _ := True
  price X := d.price X.farm.special

namespace Edition

variable {A} (E : A.Edition σ)

def chart : A.ChartBook σ where
  ok X := E.ok X.cell
  price X := E.price X.cell

@[instance_reducible] def q {O} (X : A.Cell O) : Counter S σ := ⟨_, X.farm, E.price X⟩

/-- Validity of prices. Does not require existence of a good cell! -/
structure Valid : Prop where
  nonempty : Nonempty σ
  up {O P} {X : A.Cell O} {Y : A.Cell P} :
    E.ok X → X.Arrow Y → E.ok Y
  pull {O P} {X : A.Cell O} {Y : A.Cell P} (f : X.Arrow Y) :
    E.ok X → ∀ w, EPicR.pull f.map.special.gdMap (E.price X w) = E.price Y w
  weak {O} {X : A.Cell O} :
    E.ok X → ∀ w, 0 ≤ w → E.price X w ∈ X.farm.special.gd.weak
  mounts {O} {X : A.Cell O} :
    E.ok X → (E.q X).Mounts

structure Into (F : A.Edition τ) [Finite σ]
    (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) : Prop where
  nonneg {w} : 0 ≤ w → 0 ≤ rx g w
  lit {w} : 0 ≤ w → w ≠ 0 → rx g w ≠ 0
  eq {O} {X : A.Cell O} : E.ok X → F.ok X → ∀ w, F.price X (rx g w) = E.price X w

variable [Finite σ]

lemma rx_id : rx LinearMap.id = (LinearMap.id : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)) := by
  rw [←Route.ofRat_vec, Route.ofRat_id]
  rfl

lemma Into.refl : E.Into E LinearMap.id where
  nonneg h := by rwa [rx_id, LinearMap.id_apply]
  lit _ h := by rwa [rx_id, LinearMap.id_apply]
  eq _ _ _ := by rw [rx_id, LinearMap.id_apply]

variable {E} {F : A.Edition τ}

lemma Into.mounts {g} (h : E.Into F g)
    {O} {X : A.Cell O} (ex : E.ok X) (fx : F.ok X)
    (hm : (E.q X).Mounts) : (F.q X).Mounts := by
  obtain ⟨w,q,d,p⟩ := hm
  refine ⟨rx g w, ?_, d, ?_⟩
  · change RealCoeff.Rational (F.price X _)
    rw [h.eq ex fx]
    exact q
  · change F.price X _ - _ ∈ _
    rw [h.eq ex fx]
    exact p

end Edition

lemma chamber_chart (d : Dial S σ) : (A.chamber d).chart = A.alcove d := rfl

lemma chamber_into [Finite σ] {d : Dial S σ} {e : Dial S τ} {g}
    (h : d.Includes e g) : (A.chamber d).Into (A.chamber e) g where
  nonneg := fun hw => h.nonneg hw
  lit := fun hw => h.lit hw
  eq {_ X} _ _ w := congrArg X.farm.special.hrz (h.equals w)

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
