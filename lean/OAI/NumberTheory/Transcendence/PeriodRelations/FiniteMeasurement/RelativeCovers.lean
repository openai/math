module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Fibers
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.IntegralModels
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Cusp

/-!
# Relative pulses

Interface to Paper 2's detector. Given a Scene over a generic field k,
and a compatible flag for its lattice, we obtain finite étale covers of
the measurement line describing vectors mod n in a quotient lattice.
Functions on these, evaluated on the reader label near zero, have series
with arithmetic control, common to all the complex embeddings.

We can also have the covers **spread** over an ordinary family, to
uniformly control poles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open Premeasurement Curves Betti Groups Matrix Filter MumfordTate.M
open AlgebraicGeometry CategoryTheory
open scoped LaurentSeries Polynomial Topology

variable {k : Type} [Field k] {n r : ℕ}

/-- Complex base point. -/
def coord (S : Scene n r k) (s : k →+* ℂ) (z : S.plane s) : S.line.R →+* ℂ :=
  (S.line.eval s z (S.on_plane z).isUnit).toRingHom

variable {S : Scene n r k} {P : Shape}
variable {R : Type} [CommRing R] (ι : R →+* S.line.R)

/-- Condition to get étale covers over a smaller base R.
Applied to a punctured affine line over a smooth parameter base,
k its generic field. -/
def Extends : Prop :=
  ∃ (F : Cube (Fin n) ⥤ SchFT R)
    (_ : SFT.CartNat (Sp.map ι)
      (S.F ⋙ SFT.baseChangeFunctor (Sp.map (algebraMap k[X] S.line.R))) F),
    (∀ i, Smooth (F.obj i).π) ∧ (∀ i, IsProper (F.obj i).π)

/-- Bounds at all places admitting good models (for the beacon and line)
after scaling by c. -/
def Guarded (S : Scene n r k) (f : k⸨X⸩) : Prop :=
  ∀ (v : AbsoluteValue k ℝ) (_ : IsNonarchimedean v)
    (O : Subring k) (_ : ∀ x ∈ O, v x ≤ 1)
    (c : k), c ≠ 0 →
    HasModel S.beacon (scale O.subtype c⁻¹) →
    (∀ j, v (S.d.coeff (j+1) * c^j) ≤ 1) →
    ∃ B : ℝ, ∀ i, v (f.coeff i * c^i) ≤ B

variable [StiffGeometry]

/-- Allowed frames at an anchor compatible with a flag
(on lattices ordered as in `Premeasurement`). -/
structure Sight (S : Scene n r k) (P : Shape) where
  a : k
  good : Port S P → Prop
  nonempty : ∃ x, good x
  anchor {x} : good x → x.At a
  conn {x y} : good x → good y → ∃ σ : GalC, ∀ b, σ (x.s b) = y.s b
  mon {x} : good x → ∀ p, IsFlag (x.mon p).val
  flag {x y} (hx : good x) (hy : good y)
    (σ : GalC) (hσ : ∀ b, σ (x.s b) = y.s b)
    (g : GL P.I ℂ) : x.Twined y (anchor hx) (anchor hy) σ g → IsFlag g.val

abbrev Label (P : Shape) (m : ℕ) := P.F ⊕ P.T → ZMod m

/-- Finite cover describing quotient lattice labels.
`sheet h p v` continues the sheet v from an allowed port
along path p. -/
structure Pulse (W : Sight S P)
    (ι : R →+* S.line.R)
    (A : Type) [CommRing A] [Algebra R A]
    (m : ℕ) [NeZero m] where
  sheet {x} (hx : W.good x) {z : S.plane x.s} (p : πpath x.z z) :
    Label P m ≃ Sol ((coord S x.s z).comp ι) A
  mon {x} (hx : W.good x) {z} (p : πpath x.z x.z) (q : πpath x.z z)
    (v : Label P m) :
    sheet hx (p.trans q) v = sheet hx q
      ((x.mon p).val.toBlocks₂₂.map (algebraMap ℤ (ZMod m)) *ᵥ v)
  lift {x} (hx : W.good x) {z w} (p : πpath x.z z) (q : Path z w)
    (v : Label P m) :
    ∃ u : ∀ t, Sol ((coord S x.s (q t)).comp ι) A,
      ∀ f : A, Continuous (fun t => u t f) ∧
        u 0 f = sheet hx p v f ∧
        u 1 f = sheet hx (p.trans (.mk q)) v f
  moment (J : Type) [Fintype J] [DecidableEq J] (f : J → A)
    (w : (J → Label P m) → ℤ)
    (hw : ∀ g : GL (P.F ⊕ P.T) (ZMod m), g.val.toBlocks₁₂ = 0 →
      ∀ v : J → Label P m, w (fun j => g.val *ᵥ v j) = w v) :
    ∃ c : R, ∀ {x} (hx : W.good x) {z} (p : πpath x.z z),
      ∑ v : J → Label P m, (w v : ℂ) * ∏ j, sheet hx p (v j) (f j) =
        coord S x.s z (ι c)
  series : Sol ((algebraMap S.line.R k⸨X⸩).comp ι) A
  bounds (f : A) : Guarded S (series f)
  cusp {x} (hx : W.good x)
    {z} (p : πpath x.z z)
    (δ : ℝ) (hδ : ∀ t ∈ S.poles x.s, t ≠ 0 → δ ≤ ‖t‖)
    {v : S.B x.s z ℤ}
    (hv : Brought S x.s δ z v)
    (f : A) :
    HasSum (fun i : ℤ => x.s ((series f).coeff i) * (z : ℂ) ^ i)
      (sheet hx p (fun j => ((readVec ((x.ride p).seat.coords v) j : ℤ) : ZMod m)) f)

/-- Realization of the labels by finite étale covers at all levels,
with cusp markings. -/
class Receiver : Prop where
  realize [StiffGeometry] {k : Type} [Field k] [CharZero k]
    {n r : ℕ} {S : Scene n r k} {P : Shape}
    (W : Sight S P)
    {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℚ R] [IsNoetherianRing R]
    (ι : R →+* S.line.R)
    (hinj : Function.Injective ι)
    (hfrac : ∀ u, ∃ a b : R, b ≠ 0 ∧ u * ι b = ι a)
    (hext : Extends ι)
    (m : ℕ) [NeZero m] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A),
      Module.Finite R A ∧ Algebra.Etale R A ∧ Nonempty (Pulse W ι A m)

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
