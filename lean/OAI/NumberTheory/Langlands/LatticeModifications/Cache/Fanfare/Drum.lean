module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Escort
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Bell

/-! # The T source as wy actor -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M}
variable (t)

open scoped Topology

def Tight (q : h.tY.Packet) : Prop :=
  ∃ c, ∀ᶠ i in U.f, annualSize t q i ≤ c

def drum {q} (b : Tight t q) : Bench.thread U (seats x) :=
  ⟨(x.machine m).value (t.wy q), b⟩

abbrev Podium (h : Perch x U F G m) :=
  (score h.ex U F m).Prompt F.cone .direct

/-- On any illuminated performance, T source is acting
by a passive actor of the expected weight. -/
def BeatsDrum (q : h.tY.Packet) (f : Enh h.X h.X) : Prop :=
  ∃ b : Tight t q, ∀ {A : Ac.{0}} [Tensor A]
    (u : Podium h A) (e : Performance h.X A), u.Lights e →
    let a := u.c.via (drum t b)
    Tendsto (annualSize t q) U.f (𝓝 (u.c.rank a)) ∧
      Nonempty (f ≅ e.actor a)

/-- Any chosen family of comparisons with the bare seed inputs. -/
structure Intake (h : Perch x U F G m) where
  iso (v : h.seed) : h.j.ob (h.run.obj v) ≅ (Stand.posGen h.ex U F m).obj
    (Shuttle.index v)
  move {v w} (e : h.Edge v w) :
    h.j.h.map (h.runEdge e) ≫ (iso w).hom =
      (iso v).hom ≫ Stand.mapGrain h.ex U F m v.grown w.grown e

variable {A : Ac.{0}} [Tensor A]
  {e : Performance h.X A} {u : Podium h A}

/-- Compatibility of all chosen comparisons. -/
def Blend {q} (k : t.HotY q)
    (V : t.Voucher t.hull) (b : Tight t q) (s : u.Cue e.action)
    (l : Intake h) (f : Enh h.X h.X)
    (i : f.comp h.j ≅ (t.hull.T q).src)
    (j : f ≅ e.actor (u.c.via (drum t b))) : Prop :=
  ∀ v,
    atV i.hom (h.run.obj v) ≫ (V.X v q k).iso.hom =
      atV j.hom (h.j.ob (h.run.obj v)) ≫
      (e.actor (u.c.via (drum t b))).h.map (l.iso v).hom ≫
      (s.sit (Shuttle.index v, 0) (drum t b)).hom

class DrumLaw : Prop where
  beats :
    ∀ {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
      {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
      {h : Perch x U F G m} {p : x.Buttons} {s : ℕ → ℕ}
      {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M} {a} {q},
      h.ValidAt p s → t.Voucher t.hull → t.Realizes a → t.HotY q →
      BeatsDrum t q (a.T q).src
  blend :
    ∀ {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
      {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
      {h : Perch x U F G m} {p : x.Buttons} {r : ℕ → ℕ}
      {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M} {a} {q},
      h.ValidAt p r → t.Realizes a →
        ∀ {A : Ac.{0}} [Tensor A] {e : Performance h.X A} {u : Podium h A},
        u.Lights e →
        ∀ (k : t.HotY q) (V : t.Voucher t.hull) (b : Tight t q)
          (s : u.Cue e.action), s.Plays →
        ∀ (l : Intake h) i, ∃ j, Blend t k V b s l (a.T q).src i j

end
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
