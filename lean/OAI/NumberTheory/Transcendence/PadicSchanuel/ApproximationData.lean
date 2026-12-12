module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.SplitLaw
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ExponentialCoordinates

/-!
# Arithmetic approximation and Kummer shifts

The packet specifies approximating points, roots for selected multiplicative
coordinates, and compatible p-adic embeddings. The concentration estimate gives
enough mass to embeddings realizing each prescribed shift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open Filter

structure Packet.Data {I : Type} (p n : ℕ) [Fact p.Prime] (L : ℕ) where
  h : ℕ
  sel : Fin h → Fin n
  b : I → Coord n → ℂ
  μ : I → ProductFormula.Law p
  u : I → ℕ
  m : I → ℕ
  ζ : I → ℂ
  r : I → Fin h → ℂ

variable {I : Type} {p n : ℕ} [Fact p.Prime]

/-- Embeddings reaching both the prescribed sheet and the prescribed
shift of the grid. -/
def Packet.site (c : GrowthScale I) (z : Fin n → ℂ_[p]) (t : ℂ_[p]) (tc : ℂ)
    {L : ℕ} (D : Packet.Data (I := I) p n L)
    (i : I) (a : Fin D.h → ℕ) : Set (ProductFormula.PadicAlgEquiv p) :=
  {σ | σ tc = t ∧
    (∀ j, dist (σ (D.b i j)) (exponentialCoordinates z j) ≤ Real.exp (-c.k i)) ∧
    ∀ j, ‖σ (D.r i j) / σ (D.ζ i) ^ (D.u i * a j) - 1‖ < 1}

structure Packet (c : GrowthScale I) (z : Fin n → ℂ_[p]) (t : ℂ_[p]) (tc : ℂ)
    (L : ℕ) extends Packet.Data (I := I) p n L where
  h_pos : 0 < h
  sel_inj : Function.Injective sel
  b_ne (i : I) (j) : b i j ≠ 0
  b_height (j) : c.Sub (fun i => (μ i).h (b i j))
  u_pos (i : I) : 0 < u i
  u_small : c.Sub (fun i => (u i : ℝ))
  m_large (i : I) : c.k i ^ c.a ≤ (L : ℝ) ^ m i
  m_le (i : I) : (L : ℝ) ^ m i ≤ (L : ℝ) * c.k i ^ c.a
  ζ_prim (i : I) : IsPrimitiveRoot (ζ i) (L ^ m i)
  r_pow (i : I) (j) : r i j ^ (L ^ m i) = b i (.inl (sel j))
  hits : ∀ᶠ i in c.U, ∀ a,
    c.k i ^ (1000 * c.a - 1) ≤ (μ i).mass (Packet.site c z t tc toData i a)

variable {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ} {L : ℕ}

abbrev Packet.bag (P : Packet c z t tc L) := Packet.site c z t tc P.toData

end OAI.NumberTheory.Transcendence.PadicSchanuel
