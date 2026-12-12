module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Conditions
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb

/-!
# Ports; conjugacy of fibers

Internal API for the geometric construction. Think of a port as a complex
point of the ordinary measurement line together with an integral basis (in
Betti cohomology modulo torsion).

At a common algebraic anchor, one can choose a profinite change of lattice
coordinates between two such fibers over different embeddings. This matches
monodromy and beacon marking, and is compatible with motivic frames (gauge
torsor). Obtained by étale comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open Premeasurement Curves Betti Groups Matrix Module

variable {k : Type} [Field k]
variable {n r : ℕ}

/-- A complex fiber and a lattice basis. -/
structure Port (S : Scene n r k) (P : Shape) where
  s : k →+* ℂ
  z : S.plane s
  seat : Seat S P s z

/-! ## The cusp branch -/

section

variable [StiffGeometry]
variable {A : Type} [CommRing A] (S : Scene n r A) (s : A →+* ℂ)

/-- The class v is obtained by transport from some shining disk.
The transport stays in the cusp disk of radius R.

Assuming this disk excludes the other punctures, this condition fixes a
specific continuation of the marker, as opposed to the condition
`Scene.FromCusp` which only specifies the monodromy orbit. -/
def Brought (R : ℝ) (z : S.plane s) (v : S.B s z ℤ) : Prop :=
  ∃ ε : ℝ, ∃ hε : (0 : ℂ) ∈ Metric.closedBall 0 ε,
  ∃ y : S.Over s (Metric.closedBall 0 ε) ℤ,
    Shines s S.beacon hε y ∧
    ∃ w : S.plane s, ∃ hw : (w : ℂ) ∈ Metric.closedBall 0 ε,
    ∃ p : Path w z, (∀ t, ‖(p t : ℂ)‖ < R) ∧
      S.tr s ℤ (.mk p) (S.eval s ℤ hw y) = v

variable {S s} {R : ℝ} {z : S.plane s} {v : S.B s z ℤ}

lemma Brought.fromCusp (h : Brought S s R z v) :
    S.FromCusp s z v := by
  obtain ⟨ε, hε, y, hy, w, hw, p, -, rfl⟩ := h
  exact ⟨ε, hε, y, hy, w, hw, .mk p, rfl⟩

lemma Brought.small (h : Brought S s R z v) :
    ‖(z : ℂ)‖ < R := by
  obtain ⟨_, _, _, _, _, _, p, hp, _⟩ := h
  simpa using hp 1

lemma Brought.tr {z' : S.plane s} (h : Brought S s R z v)
    (q : Path z z') (hq : ∀ t, ‖(q t : ℂ)‖ < R) :
    Brought S s R z' (S.tr s ℤ (.mk q) v) := by
  obtain ⟨ε, hε, y, hy, w, hw, p, hp, rfl⟩ := h
  refine ⟨ε, hε, y, hy, w, hw, p.trans q, ?_, ?_⟩
  · intro t; rw [Path.trans_apply]; split
    · exact hp _
    · exact hq _
  · rw [Path.Homotopic.Quotient.mk_trans, Scene.tr_trans]; rfl

lemma brought_eval {ε : ℝ} {hε : (0 : ℂ) ∈ Metric.closedBall 0 ε}
    {y : S.Over s (Metric.closedBall 0 ε) ℤ}
    (hy : Shines s S.beacon hε y)
    (hz : (z : ℂ) ∈ Metric.closedBall 0 ε) (hz' : ‖(z : ℂ)‖ < R) :
    Brought S s R z (S.eval s ℤ hz y) :=
  ⟨ε, hε, y, hy, z, hz, .refl _, fun _ => hz', by
    rw [Path.Homotopic.Quotient.mk_refl, Scene.tr_refl]; rfl⟩

end

variable {S : Scene n r k} {P : Shape}

namespace Port

variable (x y : Port S P)

/-- Lying over a specified point. -/
abbrev At (a : k) := x.s a = (x.z : ℂ)

abbrev DeRham (S : Scene n r k) (P : Shape) (a : k) :=
  Basis P.I k ((S.fiber a).HD r)

variable {a : k}

abbrev frames (hx : x.At a) (d : DeRham S P a) :=
  Cell.Frames.mk (x.seat.atBasis a hx) d

/-- Comparison jump up to gauge on the source side. -/
def Twined (hx : x.At a) (hy : y.At a) (σ : GalC) (g : GL P.I ℂ) : Prop :=
  ∃ h : Gauge x.s, ∀ d : DeRham S P a, g =
    (y.frames hy d).period⁻¹ *
      GeneralLinearGroup.map σ.toRingHom (x.frames hx d).period *
      (x.seat.universal a hx).T h

variable [StiffGeometry]

abbrev mon : πpath x.z x.z → GL P.I ℤ := x.seat.mon

/-- Transport to another port. -/
abbrev ride {w : S.plane x.s} (p : πpath x.z w) : Port S P :=
  ⟨x.s, w, x.seat.tr p⟩

lemma ride_trans {w v : S.plane x.s} (p : πpath x.z w) (q : πpath w v) :
    x.ride (p.trans q) = (x.ride p).ride q := by
  unfold ride
  rw [Seat.tr_trans]

lemma ride_refl : x.ride (.refl _) = x := by
  unfold ride
  rw [Seat.tr_refl]

/-- Monodromy matrices mod m. -/
def monImage (m : ℕ) : Set (GL P.I (ZMod m)) :=
  Set.range (fun p => GeneralLinearGroup.map (algebraMap ℤ (ZMod m)) (x.mon p))

/-- Cusp vectors mod m. -/
def cuspImage (m : ℕ) : Set (P.I → ZMod m) :=
  (fun v i => (x.seat.coords v i : ZMod m)) '' {v | S.FromCusp x.s x.z v}

end Port

abbrev wireEmb (p : Nat.Primes) : ZHat →+* ℂ :=
  (Arith.Local.stdEmbInt p.val).comp (ZHat.proj p)

/-- Profinite conjugacy, respecting motivic gauges, of observer data
over two complex embeddings of k. -/
class Conjugacy : Prop where
  conjugate [StiffGeometry] {k : Type} [Field k] [CharZero k]
    {n r : ℕ} {S : Scene n r k} {P : Shape}
    (x y : Port S P) {a : k} (hx : x.At a) (hy : y.At a)
    (σ : GalC) (hσ : ∀ b, σ (x.s b) = y.s b) :
    ∃ g : GL P.I ZHat,
      (∀ p, x.Twined y hx hy σ (GeneralLinearGroup.map (wireEmb p) g)) ∧
      ∀ m : ℕ, [NeZero m] →
        let c := GeneralLinearGroup.map (ZHat.mod m) g
        (fun u => c * u * c⁻¹) '' x.monImage m = y.monImage m ∧
        (fun v => c.val *ᵥ v) '' x.cuspImage m = y.cuspImage m

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
