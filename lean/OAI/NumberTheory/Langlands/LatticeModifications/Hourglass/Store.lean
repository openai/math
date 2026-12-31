module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Glass
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Band

/-!
# One-year certificates

Gross rank tests and rank bounds by fee. All on one tray,
ordinary shelf including the reserve badges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

def ceiling (S : Scheme) (T : Tray) : ℝ := S.roof T.kit.tokens + 1

def net (S : Scheme) (z : Cell Badge) : ℝ :=
  S.width z.A - S.tune.debt z.G

def Toll (S : Scheme) (T : Tray) (z : Cell Badge) : Prop :=
  Strings.Fee (T.shelf S.face) S.col.1 S.face z (S.width z.A) S.tune

variable {N : Ac.{0}} [Tensor N]

/-- One-year store. `v` is frozen-volume scalar. -/
structure Store (S : Scheme) (d : Draft) (T : Tray) (R : ℝ)
    (w : Weave N Badge) (r : RateCard) (c : Cost N)
    (vol : (Col → ℝ) → ℝ) (e : ℝ) (v : ℝ → ℝ) : Prop where
  legible : S.Legible d T
  installation : Installation T.badges c w
  sorted : r.Sorted T
  gap {x y} : x ∈ T.badges → y ∈ T.badges → x.slot = y.slot → T.slower x y →
    ↑(dials d).v.val * r.rate x ≤ e * r.rate y
  small : (dials d).wob ≤ mesh d.n
  drift : T.kit.tokens.card * (dials d).wob ≤ mesh d.n
  agree {x y : ℝ} : 0 ≤ x → x ≤ R → |y - x| ≤ 16 * mesh d.n →
    |v y - vol (ray S.face x)| ≤ e
  rank {X} : S.Stroke X → X ⊆ T.badges →
    |c.rank (w.b.v X) / r.unit X - v (S.width X)| ≤ e
  fee {z} : z.Fits T.badges → Toll S T z →
    (w.cell z).null c / r.unit z.A ≤ v (net S z) + e
  gate {X z} : Cell.Fits z T.badges → Toll S T z →
    (T.shelf S.face).Unary S.col.1 X →
    (T.shelf S.face).Appends S.face z X →
    (S.width z.A : ℝ) ≤ ceiling S T → UpTo (ceiling S T) X →
    (mesh d.n : ℝ) ≤ net S z →
    (∀ Y ∈ z.G, S.tune.width Y ≤ S.fan.val * crumb d 1) →
    ∀ p : Spigot (w.v z), p.Rotor c.rank → c.loss (w.gate X z p) ≤ e * r.unit X
  single {X Y} : (T.shelf S.face).Multi X → (T.shelf S.face).Multi Y →
    Disjoint X Y → (T.shelf S.face).Lags Y X → UpTo (ceiling S T) (X ∪ Y) → Balanced Y →
    Insert.Single c (w.b.mul X Y (X ∪ Y)) none (e * r.unit X)
  bank {n A} {X Y : Fin n → Badges} : n = (dials d).v.val →
    (T.shelf S.face).Bank A X Y → UpTo (ceiling S T) A →
    (∀ j, Balanced (Y j)) →
    Insert.Row c (fun j => w.b.mul (X j) (Y j) A)
      (fun j => r.copies A (X j) n) none (e * r.unit A)

class Crown : Prop where
  scan {N : Ac.{0}} [Tensor N]
      {S : Scheme} {d : Draft} {T : Tray} {R : ℝ}
      {w : Weave N Badge} {r : RateCard} {c : Cost N}
      {vol : (Col → ℝ) → ℝ} {ε v} :
    0 < ε →
    Store S d T R w r c vol (ε/16) v → Scan S d T R w r c vol ε

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
