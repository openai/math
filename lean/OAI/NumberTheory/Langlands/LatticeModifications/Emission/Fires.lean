module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivered
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Expansion

/-!
# Sending to offstage
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {A : S.Patch} {B : T.Patch} {g F : Face}

variable {i : S.Pad U} {j : T.Pad V} {a : ℝ}

variable {R : Type} {X : UFrame R} {Jd : R → Type} {Y : ∀ r, UFrame (Jd r)}
  {π : (X.bind Y).Reindex V}

lemma Years.Choir.stock (l : D.Law) {m} (h : y.Choir π q s g m) :
    (D.crowd y π g m).Stock (g.light s) :=
  Depot.crowd_stock l.toBasicLaw h.ci h.rows

namespace Shift

/-- Qualification of a direct shot: through a branched campaign of
measurements at fixed terminals. -/
structure Fires (k : Shift x b y) (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ)
    (B : T.Patch) (π : (X.bind Y).Reindex V) (g F : Face) (i : S.Pad U) (j : T.Pad V)
    (a : ℝ) : Prop where
  delivers : k.Delivers p q s B g F i j a
  choir : y.Choir π q s g j.data

namespace Fires

variable [Theme.GrowLaw] [CableKit]

lemma passport (l : D.Law) (h : k.Fires p q s B π g F i j a) :
    (D.hub x g i).Passport (D.crowd y π g j.data).book (.id _) a
      (D.sendOff k B π g F i j) := by
  have v := (h.delivers.passport l).comp (l.scanRules.passport h.choir)
  rw [mul_one] at v
  exact v

lemma pre {L : Type} {W : UFrame L} {H : Theme L} {z : Years K H}
    {t : z.Buttons} {c : W.Branch U} {k' : Shift z c x} {m : Shift z (c.trans b) y}
    {o : H.Pad W} {n : S.Records} {u v : ℝ}
    (l : D.Law) (ch : k'.Chains k m)
    (e : k'.Air t p s g o.data n u)
    (h : k.Fires p q s B π g F (o.roll c n) j a) (h' : m.Fires t q s B π g F o j v) :
    D.emit k' g o.data n ≫ D.sendOff k B π g F (o.roll c n) j =
      D.sendOff m B π g F o j := by
  unfold Depot.sendOff
  rw [← Category.assoc, Delivers.pre l ch e h.delivers h'.delivers]

section

/- Repeating the mission along a pair of reindexes, respecting
terminal partition. -/

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
  {I' : Type} {U' : UFrame I'} {f : U'.Reindex U} {b' : U'.Branch (W.bind Z)}
  {r : W.Reindex X} {z : ∀ i, (Z i).Reindex (Y (r i))}

lemma piece {t : Tempo U'} {v : Tempo (W.bind Z)} {a' : ℝ}
    (l : D.Law) (h : k.Fires p q s B π g F i j a) (si : i.tempo.Sync f t) :
    let e := π.comp (r.spreads z)
    ∀ {k' : Shift (x.pull f) b' (y.pull e)},
    k.Feeds f e k' → j.tempo.Sync e v →
    k'.Fires (p.pull f) (q.pull e) s (B.pull e) (.id _) g F
      (i.piece f t) (j.piece e v) a' →
    D.sendOff k B π g F i j ≫
      (D.crowd y π g j.data).bup.send (D.crowd y e g j.data).bup r
        (fun h => D.echo (y.pull (π.piece (r h))) (z h) g (j.data.pull (π.piece (r h)))) =
      D.echo x f g i.data ≫ D.sendOff k' (B.pull e) (.id _) g F (i.piece f t) (j.piece e v) := by
  intro e k' feed sj h'
  unfold Depot.sendOff
  rw [Category.assoc, l.scanRules.spread h.choir h'.choir,
      ← Category.assoc (D.echo x _ _ _),
      ← (h.delivers.piece l feed si sj h'.delivers).w, Category.assoc]

end

end Fires
end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
