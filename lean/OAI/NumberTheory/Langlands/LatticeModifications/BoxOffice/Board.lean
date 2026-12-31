module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Decorum

/-!
# Billboards

Geometry-only horizontal appointments.
Demand a pose `H` and layout `L`. At rational velocities, at a chosen positive mask we
can run the show empty — at any pair of rigs. Or tie to invoiced
awards (later).

An approved placement asserts horizontal permissions at this scene.
It does not enroll roles or prove a wages law; these are separate.
States are transparent: `Billboard` arranges the plot, pairing and
jubilee fields to retain the rig and pose indices.

`Board` keeps the pair of public appointment authorities with no
conditions. `Agency` lists our global horizontal requirements on
the board and masks at this field scope. Downstream APIs can require
further conditions on the same authorities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall

open Mandate Peak

/-- Public pair of authorities. -/
structure Board where
  c : Census
  g : Sovereign

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}

set_option backward.isDefEq.respectTransparency.types false in
/-- Data of placement after choosing rigs (no invoices yet). -/
structure Billboard (H : Head P) (L : Layout P) (Ω : Worth.Mask S)
    (X Y : H.D.Rig) where
  T : Track H
  σ : Summit T.path Ω
  i : σ.F.I
  u : σ.Deck false X i
  v : σ.Deck true Y i
  scope : LongBridge.Scope (Worth.mass Ω) Ω

variable {H : Head P} {L : Layout P} {Ω : Worth.Mask S}

abbrev Billboard.j {X Y} (k : Billboard H L Ω X Y) : Jubilee P :=
  ⟨⟨⟨H, k.T, Ω, k.σ⟩, L, X, Y, k.i, k.u, k.v⟩, k.scope⟩

/-- Horizontal permissions. -/
structure Placed (B : Board) (μ : ℝ) (r : Budget) (δ : ℝ)
    (j : Jubilee P) (px : j.H.Invoice false j.X) (py : j.H.Invoice true j.Y) : Prop where
  site : P.Good
  valid : j.toPairing.Valid B.c B.g
  outlook : j.Outlook
  good : j.L.Good
  full : j.L.Full μ
  festival : j.Festival μ r δ px py

structure Agency (B : Board) (l : S.Scope p) : Prop where
  basic : B.c.Basic
  reigns : B.g.Reigns
  vantage : B.g.Vantage
  proper : B.g.Proper
  estate : Bunker.EstateAPI l.ground
  audience {Ω : Worth.Mask S} :
    0 < Worth.mass Ω Ω → ∃ h ν, (l.imprint (Ω := Ω) h).Average ν
  backdrop {Ω : Worth.Mask S} :
    0 < Worth.mass Ω Ω → Nonempty (LongBridge.Scope (Worth.mass Ω) Ω)

variable {B : Board} {μ δ : ℝ} {r : Budget}

namespace Agency

variable (b : Agency B l)
include b

theorem cast (rat : P.s.Rational) (hp : P.Good) (hh : H.Enough B.c B.g.min) (pos : 0 < Worth.mass Ω Ω) :
    ∃ T σ, (Plot.mk H T Ω σ).Approved B.c B.g := by
  obtain ⟨T, t⟩ := hh.toGood.track hp rat
  obtain ⟨h, _, a⟩ := b.audience pos
  exact ⟨T, Plot.issue hp hh t b.reigns pos h a⟩

theorem decorum {q : Plot P} (ok : q.Approved B.c B.g) : q.σ.Decorum :=
  b.proper ok.accept

theorem place {q : Plot P} (ok : q.Approved B.c B.g) (hp : P.Good)
    (hw : L.Good) (hf : L.Full μ)
    {X Y : q.H.D.Rig} {px : q.H.Invoice false X} {py : q.H.Invoice true Y}
    (ties : q.Ties L r δ px py) :
    ∃ k : Billboard q.H L q.Ω X Y, Placed B μ r δ k.j px py := by
  have := b.estate
  have o := ok.outlook hp b.reigns b.vantage
  obtain ⟨i, u, v, fest⟩ := o.festival hp hw hf ties
  obtain ⟨s⟩ := b.backdrop ok.pos
  exact ⟨⟨q.T, q.σ, i, u, v, s⟩, hp, ⟨ok, hw.weak⟩, o, hw, hf, fest⟩

theorem empty (rat : P.s.Rational) (hp : P.Good) (hh : H.Enough B.c B.g.min)
    (hw : L.Good) (hf : L.Full μ)
    (pos : 0 < Worth.mass Ω Ω) (X Y : H.D.Rig)
    (r : Budget) (nn : 0 ≤ δ) :
    ∃ k : Billboard H L Ω X Y,
      Placed B μ r δ k.j (.empty _) (.empty _) := by
  obtain ⟨_, _, ok⟩ := b.cast rat hp hh pos
  exact b.place ok hp hw hf ((b.decorum ok).generous _ _ _ _ nn)

end Agency
end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
