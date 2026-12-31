module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Deficit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Flow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits

/-!
# Pure response theorem interface

All energies, ranks, moments, etc.
absolute (not divided by coefficient rank). A drive is an appropriate
read to which the pure response construction applies. It has a rank profile
and a reaction on each off-support regular payload. We record three types
of facts:

* Geometry: rank, occupation, etc. of the response.
* Cost: send inequality and reaction mismatch budget. These bound how
  much specialization gain can be attained in a drive/payload or
  rise/payload comparison. The latter controls propagation across lenses.
* Variance: upper and lower estimates for potential, directing us toward
  a payload with strong response.

All cuts in the API use emitter order.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

open _root_.MeasureTheory

/-- Quadratic-type upper bound for scalar energy. -/
def EnergyBound (K : Sky) : Prop :=
  ∀ A B : Profile K.G, K.Regular A → K.Regular B →
    K.energy (A + B) ≤ 2 * (K.energy A + K.energy B)

/-- An input for pure response. -/
structure Peeler.Drive (P : S.Peeler) (C : R.Bundle)
    (A : Profile K.G) (B : S.Ink C) : Prop where
  neutral : C.Neutral
  regular : K.Regular A
  read : S.Read C A B
  finite : S.xi C A B ≠ ⊤
  carries {d e : ℝ} : A.mass < e → e ≤ d → P.Carries d e 0 (B d) (B e)

/-- Admissible payload slot for the response. -/
structure Payload (K : Sky) (A L : Profile K.G) : Prop where
  regular : K.Regular L
  off : ∀ᵐ z ∂K.κ, A z = 0 ∨ L z = 0

/-- PF slack for a comparison at one width. -/
def clash (S : Seat R K) (C : R.Bundle) (w : ℝ) (x y : S.Ecut C w) : EReal :=
  S.ht C w x + S.ht C w y - S.ht C w (x ⊔ y) - S.ht C w (x ⊓ y)

/-- Properties on a single payload. -/
structure ReactionLaw (P : S.Peeler) (C : R.Bundle)
    (A : Profile K.G) (B : S.Ink C) (L : Profile K.G) : Prop where
  read (t : ℝ) : S.Read C L (S.react C B L t)

  uniform (t : ℝ) :
    ∀ᵐ z ∂K.κ, S.occ C L (S.react C B L t) z =
      (C.rank - S.kappa C B t) * L z

  antitone {w} (hw : L.mass < w) : Antitone (fun t => S.react C B L t w)

  rel (F : Profile K.G) (t : ℝ) : P.Rel F (S.react C B L t) (S.react C B L t)

  le_rise {w} (hA : A.mass < w) (hw : L.mass < w) (t : ℝ) :
    S.react C B L t w ≤ S.rise C B t w

  tendsto_gap (t : ℝ) :
    Tendsto (fun w => gap (S.rise C B t w ⊓ S.slot C w L) (S.react C B L t w))
      atTop (𝓝 0)

  restrict {H} (hh : Payload K A H) (h : ∀ᵐ z ∂K.κ, H z ≤ L z)
      (t : ℝ) {w} (hw : L.mass < w) :
    S.react C B H t w = S.react C B L t w ⊓ S.slot C w H

  /-- Send inequality. Add height(y) to bound PF slack; the meet is
  bottom at these widths. -/
  send {w} (hw : A.mass + L.mass < w) (y : S.Ecut C w)
      (hy : y ≤ S.slot C w L) (hfin : S.ht C w y ≠ ⊤) :
    S.ht C w (B w) - S.ht C w (B w ⊔ y) ≤ S.deficit C A B +
      ↑(∫ t in (0:ℝ)..A.moment, rk (S.react C B L t w ⊓ y))

  /-- Integrated mismatch budget: reaction fee plus asymptotic PF
  slack on exit from rise to payload. -/
  budget :
    (∫⁻ t in Set.Ioc (0:ℝ) A.moment,
      (S.deficit C L (S.react C B L t) +
        liminf (fun w => S.clash C w (S.rise C B t w) (S.slot C w L)) atTop).toENNReal)
      ≤ ENNReal.ofReal
        ((A.moment + L.moment) * (S.deficit C A B).toReal +
          A.moment * C.rank * ((K.energy L).toReal + A.moment * L.mass))

/-- Properties on a single drive. -/
structure SignalLaw (P : S.Peeler) (C : R.Bundle)
    (A : Profile K.G) (B : S.Ink C) : Prop where
  reaction {L} : Payload K A L → ReactionLaw P C A B L

  mono : Monotone (S.kappa C B)
  left (t : ℝ) : Tendsto (S.kappa C B) (𝓝[<] t) (𝓝 (S.kappa C B t))
  origin {t} (ht : t ≤ 0) : S.kappa C B t = 0
  late {t} (ht : A.moment < t) : S.kappa C B t = C.rank
  mean :
    (∫ t in (0:ℝ)..A.moment, C.rank - S.kappa C B t) = (S.occ C A B).moment

  rise_fin {w} (hw : A.mass < w) (t : ℝ) :
    S.ht C w (S.rise C B t w) ≠ ⊤

  potential_nonneg : 0 ≤ S.potential C B

  zero_potential (h : (S.occ C A B).moment = 0) :
    S.potential C B = 0

  /-- Passive test lower bound. -/
  test (z : ℝ → C.Cutᵒᵈ) (hanti : Antitone z) (hz : ∀ t, C.Clear (z t).ofDual)
      {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ t in a..b, (S.occ C A (B ⊓ S.draw C A (z t))).moment - t * rk (z t)) +
      a * (S.occ C A B).moment - C.rank * a^2 / 2 ≤ S.potential C B

  /-- Upper bound for adding another drive. -/
  increment {L Y} (hL : Payload K A L) (hY : P.Drive C L Y) :
    S.potential C (B ⊔ Y) ≤ S.potential C B +
      (∫ t in (0:ℝ)..A.moment, (S.occ C L (S.react C B L t ⊓ Y)).moment) +
      C.rank * L.moment^2 / 2

  /-- Compatibility with scalar-shifted drives. -/
  shift {A' B'} (h' : P.Drive C A' B') {F} (hF : K.Regular F)
      (h : ∀ᶠ e in atTop, ∀ d : ℝ, F.mass ≤ d - e →
        P.Carries d e F (B' d) (B e))
      (hm : (S.occ C A B).moment + C.rank * F.moment ≤ (S.occ C A' B').moment)
      (t : ℝ) :
    S.kappa C B' (t + F.moment) = S.kappa C B t ∧
      ∀ {L}, Payload K A L → Payload K A' L → ∀ w, L.mass < w →
        S.react C B' L (t + F.moment) w = S.react C B L t w

  congr {D : R.Bundle} {i : IsoA C.gen D.gen} (hi : C.Fits D i)
      {A' B'} (h' : P.Drive D A' B') {L}
      (hL : Payload K A L) (hL' : Payload K A' L) :
    let g (w) (x : S.Ecut C w) : S.Ecut D w :=
      OrderDual.toDual ((_ ◁ₐ i.hom).push x.ofDual)
    (∀ᶠ w in atTop, g w (B w) = B' w) →
      ∀ t w, L.mass < w → g w (S.react C B L t w) = S.react D B' L t w

  /-- Two external cylinder inequalities. -/
  sandwich (N : R.Bundle) (hn : N.Neutral) {A' B'}
      (h' : P.Drive (C.tensor N) A' B')
      (z : N.Cutᵒᵈ) (hz : N.Clear z.ofDual)
      {L} (hL : Payload K A L) (hL' : Payload K A' L) :
    let f (w) (x : S.Ecut C w) : S.Ecut (C.tensor N) w :=
      OrderDual.toDual ((tAssoc _ _ _).hom.push ((tRight N.gen).sub x.ofDual))
    let g (w) := S.st (C.tensor N) w (OrderDual.toDual ((tLeft C.gen).sub z.ofDual))
    ((∀ᶠ w in atTop, f w (B w) ⊓ g w ≤ B' w) →
      ∀ t w, L.mass < w →
        f w (S.react C B L t w) ⊓ g w ≤ S.react (C.tensor N) B' L t w) ∧
    ((∀ᶠ w in atTop, B' w ≤ f w (B w) ⊔ g w) →
      ∀ t w, L.mass < w →
        S.react (C.tensor N) B' L t w ≤ f w (S.react C B L t w) ⊔ g w)

/-- Global theorem interface. -/
class ResponseAPI : Prop where
  signal {R : Arith} {K : Sky} [Arith.Ambient R] [Arith.Full R] [Arith.Trimmed R]
    {S : Seat R K} {P : S.Peeler} {C : R.Bundle} {A : Profile K.G} {B : S.Ink C} :
    S.Valid → P.Valid → EnergyBound K →
      P.Drive C A B → SignalLaw P C A B

namespace Same

variable {C : R.Bundle} {B B' : S.Ink C}

theorem rise (h : S.Same C B B') (t : ℝ) :
    S.Same C (S.rise C B t) (S.rise C B' t) := by
  filter_upwards [h] with w hw
  unfold Seat.rise
  rw [hw]

theorem kappa (h : S.Same C B B') : S.kappa C B = S.kappa C B' := by
  funext t
  unfold Seat.kappa
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [h.rise t] with w hw
  rw [hw]

theorem potential (h : S.Same C B B') : S.potential C B = S.potential C B' := by
  unfold Seat.potential
  rw [h.kappa]

theorem react (h : S.Same C B B') : S.react C B = S.react C B' := by
  funext L t v
  unfold Seat.react
  split
  · apply congrArg lim
    apply Filter.map_congr
    filter_upwards [h.rise t] with w hw
    rw [hw]
  · rfl

end Same

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
