module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.OrbitDefs

/-!
# Output of a polynomial orbit bound

That the completed lattice spanned by an orbit has an isogeny
certificate, with small multiplier and small basis of saturation.
We use split coordinates (`Summand`).

See `OrbitCert` for inclusions with the closed orbit span in
the profinite completion (coordinates in `ZHat`); in particular
the multiplier there is strictly positive.
See also e.g. `OrbitCert.unique` in `One/E/Orbit`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Orbit

open MumfordTate.E Matrix

variable {G n : Type*} [Group G] [DecidableEq n] [Fintype n]

/-- Small coordinates for a basis, a completion to a full basis
and its inverse. -/
structure SmallBasis (W : Summand n) (B : ℕ) : Prop where
  fwd : ∀ i j, (W.B.val i j).natAbs ≤ B
  inv : ∀ i j, (W.B⁻¹.val i j).natAbs ≤ B

/-- Orbit bound for one vector. `B` is a bound in absolute value
(not bit length). -/
def Small (ρ : G →* GL n ZHat) (e : n → ℤ) (B : ℕ) : Prop :=
  ∃ (W : Summand n) (d : ℕ), OrbitCert ρ e W d ∧ d ≤ B ∧ SmallBasis W B

/-- Polynomial orbit bound in terms of input size and the bit
length of a vector, with exponent `C`. -/
def Bound (ρ : G →* GL n ZHat) (X C : ℕ) : Prop :=
  ∀ (Y : ℕ) (e : n → ℤ), (∀ i, (e i).natAbs ≤ 2 ^ Y) →
    Small ρ e (2 ^ ((X + Y) ^ C))

variable {ρ : G →* GL n ZHat} {e : n → ℤ} {W : Summand n} {B B' X X' C C' : ℕ}

lemma SmallBasis.mono (h : SmallBasis W B) (hle : B ≤ B') :
    SmallBasis W B' where
  fwd i j := (h.fwd i j).trans hle
  inv i j := (h.inv i j).trans hle

lemma SmallBasis.dual (h : SmallBasis W B) : SmallBasis W.dual B where
  fwd i j := h.inv j i
  inv i j := h.fwd j i

lemma Small.mono (h : Small ρ e B) (hle : B ≤ B') :
    Small ρ e B' := by
  obtain ⟨W,d,hw,hd,hb⟩ := h
  exact ⟨W,d,hw, hd.trans hle, hb.mono hle⟩

lemma Bound.monoX (h : Bound ρ X C) (hx : X ≤ X') :
    Bound ρ X' C :=
  fun y e he => (h y e he).mono (by gcongr)

lemma Bound.monoC (h : Bound ρ X C) (hx : 1 ≤ X) (hc : C ≤ C') :
    Bound ρ X C' :=
  fun y e he => (h y e he).mono (by gcongr)

end OAI.NumberTheory.Transcendence.PeriodRelations.Orbit
