module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder.Local.Ticket
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Travel
public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler
public import OAI.NumberTheory.Langlands.EN.Lift

/-!
# Dais for launches

Package of active and passive tickets, before search. At any resizing
of the lifted world, fix generic and local recorder. Each slate request
is handled in one shot:
* kite tickets for large tiles at any scale;
* passive tickets at same scale and conductor.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN Thick ArithmeticGeometry.Langlands.Adic Filter

variable [Env] {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}

/-- Recorder choice at each resizing. -/
structure Dais (S : LMS.Stage C n) (δ : ℝ) (v : V) (p : ℕ) [Fact p.Prime] where
  R {k T} (u : S.Ruler k T) : Recorder T δ
  station {k T} (u : S.Ruler k T) : (R u).Local v p

namespace Dais

variable {S : LMS.Stage C n} {δ : ℝ} {v : V} {p : ℕ} [Fact p.Prime]
  (d : Dais S δ v p)
  {W : World kit V} {F}
  {K : GField} {a : Nat.Primes}
  (L : Lift W S F) (b : Jets.Projection (W.loc v) K a)

def hoist {k T} (u : S.Ruler k T) (D : ℝ) (m : Marker K.G) (t : ℝ) :=
  u.loc v ((L.loc v).map (b.kite D m t).state)

variable [LiftGeo.SolidAPI]
  (ρ : Gp p → K.G) {Ω : Type} [Finite Ω] [Nonempty Ω]
  (r : Slate K.G (Probe Ω (p := p)))
  (s : Shot r.q)

def Covers (D : ℝ) : Prop :=
  ∀ {k T} (u : S.Ruler k T), ∃ c : Conductor s.toSplit (T.L v),
    (∀ Ξ [Finite Ξ] [Nonempty Ξ], (d.station u).Ticket Ξ r s c) ∧
    ∀ m ∈ r.ms, c.Has
      (fun i => hoist L b u D (r.src ρ s m i) (r.N*r.w))
      (hoist L b u D (r.tgt ρ m) (r.N*r.v))

def Ready : Prop :=
  ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] (r : Slate K.G (Probe Ω (p := p))),
    ∃ s, ∀ᶠ D in atTop, d.Covers L b ρ r s D

end Dais
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
