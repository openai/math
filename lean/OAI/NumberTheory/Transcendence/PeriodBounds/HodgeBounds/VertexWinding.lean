module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StageNodes
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.WindingRule

/-!
# Intermediate vertices and winding

*Arithmetic estimates* H and §11. Statements.

`Match` says two plays differ by vertex changes of frame, with consistency
at the arc vertices and shear columns carried along. `Telescope` gives the
cancellation of all intermediate changes. `FormalMatch` handles the case of
winding. `BettiMatch` handles the passage from arithmetic to Betti over
whole packets.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.WindingLayout

open VolumeComparison Puiseux AnnularComparison Equiv CompositeHeights Matrix
open scoped Alphabet

section
variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V} (L : WindingLayout b a)

namespace Score
variable {L} {g : RouteSelection V} {R : Type} [CommRing R]

def Match (vary : Bool) (s s' : L.Score g R) (β : ∀ j, L.Gauge j) : Prop :=
  (∀ j i n, Jet.LinesUp (b.f j).C (L.F j) a.b vary s.σ (s.point j i n)) ∧
  s'.σ = s.σ ∧
  ∀ (j : b.B) (i : b.rank j), ∃ A : g.Node (b.key j) i → L.G j,
    (∀ n, s'.point j i n = (L.F j).push (A n) (s.point j i n)) ∧
    L.red j (A 0) = β j ∧
    s'.col j i = (L.red j (A (Fin.last _))).val *ᵥ s.col j i

def transmit {S : Type} [CommRing S] (s : L.Score g R) (φ : R →+* S) : L.Score g S where
  σ := φ.comp s.σ
  point j i n := φ.comp (s.point j i n)
  col := s.col

end Score

def MarkTransport : Prop :=
  ∀ {g : RouteSelection V} {R S : Type} [CommRing R] [CommRing S]
    (s : L.Score g R) (φ : R →+* S) (k : L.Kits) (vary : Bool)
    (C : ℕ) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ),
    GeneralLinearGroup.map φ (s.play k vary C l v d) =
      (s.transmit φ).play k vary C l v d

/-- β as acting on labels (with a cold spectator change c too). -/
def relabelBy (β : ∀ j, L.Gauge j) (c : Perm L.C) : Perm L.X :=
  L.rack.perm (fun j => L.finger j (β j), c)

def Telescope : Prop :=
  ∀ {g : RouteSelection V} {R : Type} [CommRing R]
    (s s' : L.Score g R) (k : L.Kits) (vary : Bool)
    (β : ∀ j, L.Gauge j) (c : Perm L.C)
    (C : ℕ) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ),
    L.Ready k vary → Score.Match vary s s' β →
    let P := pm R (L.turn (L.relabelBy β c) l v d)
    s'.play k vary C l v d = P * s.play k vary C l v d * P⁻¹

def FormalMatch : Prop :=
  ∀ {t : Tent V} {e : ℕ+} (m : L.LoopData t e),
    (V.sheet = none ∨ t.normalize = true) → m.Pinned →
    ∀ n,
    Score.Match t.normalize m.rig.score (m.rig.score.transmit (tint e n))
      (fun j => (L.grip j).wind ^ n) ∧
    ∀ j x hx,
      ∃ A, (tint e n).comp (m.rig.startsAt j x hx).π = (L.F j).push A (m.rig.startsAt j x hx).π ∧
        (x = none → L.red j A = (L.grip j).wind ^ n) ∧
        (x ≠ none → A = 1)

/-- Passage from arithmetic to performance. Gives in particular
the evaluation of the steps by naturality, using the ring of
absolutely converging series. -/
def RealizationEstimate : Prop :=
  ∀ {t : Tent V} {i : I} {p : a.Choice i} {e : ℕ+} (m : L.LoopData t e)
    (D : L.Hears t p e) {s w} (h : t.Audible e s w),
    let z := D.performance m.rig h
    (∃ z' : L.Score t.g (absoluteRing p.σ (fuse s w)),
      z'.transmit (absoluteRing ..).subtype = m.rig.score ∧
      z'.transmit (evalRingHom ..) = z) ∧
    ∀ {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ),
      m.listen p s w l v d = z.play m.kits t.normalize t.C l v d

def BettiMatch : Prop :=
  ∀ {t : Tent V} {i : I} {p : a.Choice i} {e : ℕ+} (m : L.LoopData t e)
    (D : L.Hears t p e),
    House t a → a.TunedIn p t.g → m.Valid →
    ∀ (u : t.Seat) (c : b.Cast p u),
    Score.Match t.normalize (D.performance m.rig (u.audible e)) (L.betti c)
      (L.code p u.s u.z c.y)

end

def VertexWinding : Prop :=
  FormalWind ∧
  ∀ [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V} (L : WindingLayout b a),
    L.MarkTransport ∧ L.Telescope ∧ L.FormalMatch ∧ L.RealizationEstimate ∧ L.BettiMatch

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.WindingLayout
