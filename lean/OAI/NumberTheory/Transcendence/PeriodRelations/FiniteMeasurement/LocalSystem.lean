module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.RelativeCovers
public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs

/-!
# Radar — arithmetic local system for ports

Internal interface: path terminology and the Radar data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open Premeasurement Curves Betti Groups Matrix
open AlgebraicGeometry CategoryTheory Site EtSite
open scoped LaurentSeries Polynomial

/-! ## Path conventions -/

variable {k : Type} [Field k] {n r : ℕ}

abbrev gate (S : Scene n r k) := Sp.map (algebraMap k[X] S.line.R)

instance loc (S : Scene n r k) : IsLocalization.Away S.d S.line.R :=
  (show ∀ L : Line k, IsLocalization.Away L.d L.R from fun _ => inferInstance) S.line

instance (S : Scene n r k) : IsOpenImmersion (gate S) :=
  IsOpenImmersion.of_isLocalization S.d

section
variable (S : Scene n r k) (s : k →+* ℂ) (z : S.plane s)

lemma coord_poly :
    (coord S s z).comp (algebraMap k[X] S.line.R) = Polynomial.eval₂RingHom s z := by
  apply DFunLike.ext
  intro f
  exact IsLocalization.Away.lift_eq (g := Polynomial.eval₂RingHom s z)
    (S := S.line.R) S.line.d (S.on_plane z).isUnit f

lemma coord_base :
    (coord S s z).comp (algebraMap k S.line.R) = s :=
  DFunLike.ext _ _ (S.line.eval s z (S.on_plane z).isUnit).commutes

lemma coord_gate :
    (gate S).pt (Sp.pt (coord S s z)) = point s z := by
  rw [gate, Sp.map_pt, Sp.toRingHom_pt, coord_poly]

end

/-- Universal evaluation on the plane. -/
def pano (S : Scene n r k) (s : k →+* ℂ) :
    C(S.plane s, (Sp S.line.R).pt ℂ) where
  toFun z := Sp.pt (coord S s z)
  continuous_toFun := by
    rw [((gate S).isOpenEmbedding_pt).continuous_iff]
    simp only [Function.comp_def, coord_gate]
    exact (continuous_point s).comp continuous_subtype_val

variable {S : Scene n r k} {P : Shape}

def Port.geo (x : Port S P) : (Sp S.line.R).GeomPt :=
  Arch.toGeomPt (pano S x.s x.z)

lemma Port.rv (x : Port S P) : x.geo.rv = coord S x.s x.z :=
  Sp.pre_map _

/-- Étale path between points of ports. -/
abbrev Scan (x y : Port S P) := EtPath x.geo y.geo

/-- Port over rational anchor: Galois path. -/
def fieldEmb (x y : Port S P) {a} (hx : x.At a) (hy : y.At a)
    (σ : GalC) (hσ : ∀ b, σ (x.s b) = y.s b) :
    EtEmbedding x.geo y.geo :=
  EtEmbedding.ofRing σ.toRingHom (by
    rw [x.rv, y.rv]
    change σ.toRingHom.comp (coord ..) = _
    apply IsLocalization.ringHom_ext (Submonoid.powers S.d)
    rw [RingHom.comp_assoc, coord_poly, coord_poly]
    apply Polynomial.ringHom_ext
    · simp [hσ]
    · simp [← hx, ← hy, hσ])

variable [EtaleAnFacts] [StiffGeometry]

/-! ## Action and labels -/

/-- Path action in adelic lattice frames. -/
structure Sweep (S : Scene n r k) (P : Shape) where
  ρ (x y : Port S P) : Scan x y → GL P.I ZHat
  refl x : ρ x x (.refl _) = 1
  trans {x y z} (p : Scan x y) (q : Scan y z) :
    ρ x z (p.trans q) = ρ y z q * ρ x y p
  cont (x) : Continuous (ρ x x)
  ride (x) {w} (p : πpath x.z w) :
    ρ x (x.ride p) (Arch.path (pano S x.s) p) = 1
  mon (x) (p : πpath x.z x.z) :
    ρ x x (Arch.path (pano S x.s) p) =
      GeneralLinearGroup.map (algebraMap ℤ ZHat) (x.mon p)

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  [Algebra.Etale R A] [Module.Finite R A]
variable (ι : R →+* S.line.R)

abbrev siteOver := EtSite.map (Sp.map ι)
abbrev Port.over (x : Port S P) : (Sp R).GeomPt := siteOver ι x.geo

variable [ConnectedSpace (PrimeSpectrum R)]

variable (A) in
/-- Labeling of a cover's sheets (the map from vectors, not necessarily
an equivalence). -/
structure Labels (D : Sweep S P) (m : ℕ) [NeZero m] where
  val (x : Port S P) : (P.I → ZMod m) → Sol (x.over ι).rv A
  compat {x y} (p : Scan x y) (v) :
    ((siteOver ι).sendPath p).trSol (val x v) =
      val y ((D.ρ x y p).val.map (ZHat.mod m) *ᵥ v)

/-- A matching series. -/
structure Tone {D : Sweep S P} {m : ℕ} [NeZero m]
    (b : Labels A ι D m) (series : Sol ((algebraMap S.line.R k⸨X⸩).comp ι) A) : Prop where
  bounds (f : A) : Guarded S (series f)
  cusp (x : Port S P) (δ : ℝ) (hδ : ∀ t ∈ S.poles x.s, t ≠ 0 → δ ≤ ‖t‖)
    {v} (hv : Brought S x.s δ x.z v) (f : A) :
    HasSum (fun i : ℤ => x.s ((series f).coeff i) * (x.z : ℂ) ^ i)
      (b.val x (fun j => (x.seat.coords v j : ZMod m)) f)

/-- Sweep plus realizations. -/
structure Radar (S : Scene n r k) (P : Shape) extends Sweep S P where
  twined (x y : Port S P) {a} (hx : x.At a) (hy : y.At a)
    (σ : GalC) (hσ : ∀ b, σ (x.s b) = y.s b) (p : Nat.Primes) :
    x.Twined y hx hy σ (GeneralLinearGroup.map (wireEmb p)
      (ρ x y (fieldEmb x y hx hy σ hσ).path))
  arith (x : Port S P) (_ : MumfordTate.LandsIn x.s qbar) {a} (hx : x.At a)
    (σ : GalC) (hσ : ∀ b, σ (x.s b) = x.s b) (p : Nat.Primes) :
    GeneralLinearGroup.map ((algebraMap ℤ_[p] ℚ_[p]).comp (ZHat.proj p))
        (ρ x x (fieldEmb x x hx hx σ hσ).path) =
      (S.fiber a).etTrans p (galCRes σ) (x.seat.atBasis a hx) (x.seat.atBasis a hx)
  extend {R : Type} [CommRing R] [Algebra ℚ R] [IsNoetherianRing R]
    (ι : R →+* S.line.R) (_ : Function.Injective ι) (h : Extends ι)
    (x : Port S P) (p : Scan x x) (hp : (siteOver ι).sendPath p = 1) :
    ρ x x p = 1
  tone [Nonempty (Port S P)]
    {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    (ι : R →+* S.line.R)
    {A : Type} [CommRing A] [Algebra R A]
    [Algebra.Etale R A] [Module.Finite R A]
    {m : ℕ} [NeZero m] (b : Labels A ι toSweep m) :
    ∃ series, Tone ι b series

class Radars : Prop where
  exists_radar [EtaleAnFacts] [StiffGeometry]
    {k : Type} [Field k] [CharZero k]
    {n r : ℕ} (S : Scene n r k) (P : Shape) :
    Nonempty (Radar S P)

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
