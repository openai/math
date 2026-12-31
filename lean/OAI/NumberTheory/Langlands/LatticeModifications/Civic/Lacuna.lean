module

public import OAI.NumberTheory.Langlands.LatticeModifications.Civic.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Perigone.Lock
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Zenith
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Frond

/-!
# Reference W over the whole sector

Pairwise issuance, and assessment of W on eligible year words
throughout the sector, against any approved opal at a base donor.
No uniform speed quantification
over donors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Civic
open ArithmeticIntersections Arith FundamentalCurve Supply Solo Billet Twilight Clearance Slam Couture
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

open Filter Inspector Moray Filigree Wall KH Perigone
open scoped _root_.Topology

section

variable [VelocityKit.{0}] {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {g : Rise l Unit} {I : Type} {U : UFrame I}
  {d : Deck U} {t : Terrain l y} {j : ℕ} {a : District g}
  {z : ℚ} {w : I → Sigils}
  {u v : ∀ i, o.Cuts S (w i)}

omit [HaveSun] [Wires.ExtensionKit]

omit [VelocityKit] in
private theorem two
    {m : ∀ i, o.Cuts S (w i)}
    (h : AtOrBelow d t w u v)
    (k : AtOrBelow d t w v m) :
    AtOrBelow d t w u m := by
  have b := Tendsto.add h k
  simp_rw [add_zero, ← add_div] at b
  exact squeeze_zero
    (fun _ => div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le)
    (fun _ => div_le_div_of_nonneg_right (gap_triangle ..) (Terrain.unit_pos ..).le) b

omit [VelocityKit] in
private theorem one
    (e : Tendsto (fun i => rdist (u i) (v i) / t.unit B.gears (w i)) U.f (𝓝 0)) :
    AtOrBelow d t w u v :=
  squeeze_zero
    (fun _ => div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le)
    (fun _ => div_le_div_of_nonneg_right (gap_le_rdist ..) (Terrain.unit_pos ..).le) e

theorem kinsman (h : StampSat d t j a z w v) :
    StampSat d t j a z w u ↔
    Tendsto (fun i => rdist (u i) (v i) / t.unit B.gears (w i)) U.f (𝓝 0) := by
  refine ⟨fun k => k.unique h, fun e => ⟨?_, ?_⟩⟩
  · intro k hk
    apply two (h.upper k hk)
    refine one ?_
    simp_rw [fun i => rdist_comm (v i) (u i)]
    exact e
  · exact fun k b => two (one e) (h.least k b)

end

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] in
private lemma iso {C : Ac.{0}} [Tensor C] {S T : WireSys C} {X}
    (f : S.Emb T) (p q : S.pred X) : rdist (f p) (f q) = rdist p q := by
  simp only [rdist, WireSys.Emb.gap_app]

variable {T : Tower W.B} [T.ProductLaws] [Absorption T.K]
  {a : Dusk.Watch W T} {R M : T.Lock}

/-- W assay setup. All the plaque data are local, though constant
across the sector. -/
structure Pulse (u : Theater W) where
  P : Pantry u.g
  t : Terrain u.l (fun _ => u.s.a)
  K : Set S.clock.Color
  f : Face
  j : ℕ
  v : S.FanMap

variable [VelocityKit.{0}] {u : Theater W}

abbrev Pulse.Charged (p : Pulse u) (D : Daylight S) (r : Reservoir) (g : Audience u a R)
    (d : u.I) (o : W.bg.Opals S g.seat.sys) :=
  p.P.Clear (o := (u.donor d).out) D r p.K p.t p.f p.j p.v (o.visit (g.turn d))

variable [Serre.Available.{0}]

structure Lacuna (p : Pulse u) (D : Daylight S) (r : Reservoir) (c : Census)
    (g : Audience u a R) : Prop where
  frond (d : u.I) : Frond D r c (u.donor d).out u.l
  tie (d₀ d : u.I) : ∃ o, p.Charged D r g d₀ o ∧ p.Charged D r g d o

namespace Lacuna
variable {p : Pulse u} {D : Daylight S} {r : Reservoir} {c : Census}
  {g : Audience u a R} (h : Lacuna p D r c g) {d₀ : u.I}
  {o : W.bg.Opals S g.seat.sys} (chg : p.Charged D r g d₀ o)

include h

theorem issue (d : u.I) : ∃ o, p.Charged D r g d o :=
  let ⟨o, a, _⟩ := h.tie d d
  ⟨o, a⟩

variable {I : Type} {U : UFrame I} {deck : Deck U} {f : Face}
  (berth : Berth p.t p.f f deck)
  {x : PIT.Qty} {A : I → Tokens} {n : I → Marker} {z : ℚ}
  (tier : Tier deck p.f 3 x A n)
  (live : XP.Live p.f (p.P.rate D p.K) x z)
  (pos : 0 < z)

include chg berth tier live pos

private theorem sat_here :
    StampSat (o := (u.donor d₀).out)
      deck p.t p.j (p.P.district D p.v) z (glyph deck A)
      (fun i => g.turn d₀ (o z (glyph deck A i))) :=
  ((h.frond d₀).garnish berth chg).saturated tier live pos

/-- Apply any opal approved at d₀, assay at any d. Not asserting `Charged`
at d. -/
theorem reference (d : u.I) :
    StampSat (o := (u.donor d).out)
      deck p.t p.j (p.P.district D p.v) z (glyph deck A)
      (fun i => g.turn d (o z (glyph deck A i))) := by
  obtain ⟨op, a, b⟩ := h.tie d₀ d
  have near := (h.sat_here chg berth tier live pos).unique (h.sat_here a berth tier live pos)
  apply (kinsman (h.sat_here b berth tier live pos)).mpr
  refine near.congr (fun i => ?_)
  exact congrArg (· / _) ((iso (g.turn d₀) _ _).trans (iso (g.turn d) _ _).symm)

/-- Invariance of *horizontal* W assay readings from these approvals.
Even if the opal one starts with is not assured clearance everywhere, its
measurement is close in arithmetic rank to that of any approved opal at d. -/
theorem proximity {d : u.I} {o' : W.bg.Opals S g.seat.sys} (other : p.Charged D r g d o') :
    Tendsto (fun i => rdist (o z (glyph deck A i)) (o' z (glyph deck A i)) /
      p.t.unit W.bg.gears (glyph deck A i)) U.f (𝓝 0) :=
  ((h.reference chg berth tier live pos d).unique
    (h.sat_here other berth tier live pos)).congr fun _ =>
      congrArg (· / _) (iso (g.turn d) _ _)

/-- Hence for cut sequences at any user level M:
match the horizontal reference (in the joint level) iff
the assay reading measures saturation after specialization.
This is true at any fixed d in the sector. -/
theorem compares (v : Audience u a M) (d : u.I)
    (x' : ∀ i, W.bg.Cuts S v.seat.sys (glyph deck A i)) :
    StampSat (o := (u.donor d).out)
      deck p.t p.j (p.P.district D p.v) z (glyph deck A) (fun i => v.turn d (x' i)) ↔
    Tendsto (fun i => rdist (lit M R (x' i)) (peek M R (o z (glyph deck A i))) /
      p.t.unit W.bg.gears (glyph deck A i)) U.f (𝓝 0) := by
  let e := (a.sheet (u.entry T d).donor).still.comp (joint M R).unarySub.incl
  refine (kinsman (h.reference chg berth tier live pos d)).trans ?_
  constructor
  · exact fun k => k.congr fun _ => congrArg (· / _) (iso e _ _)
  · exact fun k => k.congr fun _ => congrArg (· / _) (iso e _ _).symm

end Lacuna
end OAI.NumberTheory.Langlands.LatticeModifications.Civic
