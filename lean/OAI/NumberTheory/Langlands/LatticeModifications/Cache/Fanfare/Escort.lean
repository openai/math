module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Brass
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Loud

/-! # Escort a period through activation -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT
open scoped Ac

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}

abbrev score [Serre.Available.{0}] (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :
    Folio (x.machine m) Idle F :=
  let b := (x.stage U).bill F m
  ⟨b.edict, b.reader, x.garden U F m, b.stamp⟩

abbrev seats (x : Years K S) (i : I) := (x i).bench

section
variable {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}

abbrev AwardX {s : Bench.Setting U (seats x)} (w : s.Watts)
    (e : Performance h.X (Bench.thread U (seats x))) :=
  Awards (s := s) (L := F.cone) (m := .direct) (score h.ex U F m) w e

abbrev AwardY {s : Bench.Setting U (seats x)} (w : s.Watts)
    (e : Performance h.Y (Bench.thread U (seats x))) :=
  Awards (s := s) (L := G.cone) (m := .direct) (score h.ey U G m) w e

variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M}

variable (t)

/-- Consequence at one station for all rank-one periods. -/
def Carries : Prop :=
  ∀ {s : Bench.Setting U (seats x)} (w : s.Watts) {eX eY}
    {a : Bench.thread U (seats x)} (g : Mor a a),
    AwardX (h := h) w eX → AwardY (h := h) w eY →
    Bench.Thread.wt a = 1 →
    (∀ p, (t.rack.SAt p).Both (Conveys eX eY g)) ∧
    (∀ q, t.HotY q → (t.rack.T q).Both (Conveys eX eX g))

end

/-- Escort interface; assumes the license inputs (`Loud`) of a
safe trolley at an activated station. -/
class EscortLaw : Prop where
  carries :
    ∀ {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
      {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
      {h : Perch x U F G m} {p : x.Buttons} {s : ℕ → ℕ}
      {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M},
      h.ValidAt p s → Loud t → Carries t

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
