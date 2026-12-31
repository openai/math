module

public import OAI.NumberTheory.Langlands.LatticeModifications.Settlement
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.WattOff

/-!
# Box sales information

The service provides flags in the outer depot, settling all
qualified bills, and the density criterion for qualified banks.
Here we formulate these properties per word, split and bank;
the windows can be shared between different applications of the criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac

universe u
variable {I : Type u} {U : UFrame I} {J : Type} (V : UFrame J)
  {P : Depot J} {v : Viewport U} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
  {X Y Z : Aerial C} {d : ℕ}

def Depot.Table.deposit {Y : Aerial (fun ji : J × I => C ji.2)}
    (t : P.Table) (x : JetFlag ((P.outer I).shutter (v.outer V) Y) d) (p h : ℝ) :
    Y.Pic (v.outer V) :=
  Snapshot.push _ ((t.outer I).bill (v.outer V) Y) (x.cut p h)

/-- Data at a word. -/
structure BoxWindow (P : Depot J) (v : Viewport U) (X : Aerial C) (d : ℕ) where
  density : ℝ
  flags (a : (X.outer V).Watt) : JetFlag ((P.outer I).shutter (v.outer V) a.target) d
  u (a) : (flags a).u = density

variable {V}

namespace BoxWindow

variable (x : BoxWindow V P v X d)

abbrev plain : JetFlag ((P.outer I).shutter (v.outer V) (X.outer V)) d :=
  x.flags (X.outer V).off

omit [∀ i, Subsingleton (Eval (C i))] in
lemma pos (h : 0 < x.density) (a) : 0 < (x.flags a).u := (x.u a).symm ▸ h

/-- Settlement law, relative to stage rectangles. -/
structure Welcome (D : Rectangles P v X) : Prop where
  natural (a) (t : P.Table) (p h) :
    t.deposit V (x.flags a) p h = a.record _ (t.deposit V x.plain p h)
  settle (a) {t hi H} : Exposure D t hi H →
    Settlement D (a.record _) (x.flags a) t hi H

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

/-- Compatibility for a binary split. -/
def Pair (y : BoxWindow V P v Y d) (z : BoxWindow V P v Z d)
    (s : Aerial.Sends (X.outer V) (Y.outer V) (Z.outer V)) :=
  ∀ a b c f, ((P.outer I).split (v.outer V) (s.watt a b c f)).Jets
      (x.flags a) (y.flags b) (z.flags c)

lemma Pair.plain {x : BoxWindow V P v X d} {y : BoxWindow V P v Y d} {z : BoxWindow V P v Z d}
    {s : Aerial.Sends (X.outer V) (Y.outer V) (Z.outer V)} (h : Pair x y z s) :
    ((P.outer I).split (v.outer V) s).Jets x.plain y.plain z.plain := by
  rw [← s.watt_off]
  exact h ..

open Crystal

variable {n : Type} [Fintype n] {X Y : n → Aerial C}

local notation "num(" k ")" => Fintype.card k

/-- Bank with n entries. Use singleton to access single split.
Applicable in positive dimension and positive density. -/
structure Bank (κ : Type) [Fintype κ]
    (x : ∀ k, BoxWindow V P v (X k) num(κ))
    (y : ∀ k, BoxWindow V P v (Y k) num(κ)) (z : BoxWindow V P v Z num(κ))
    (s : ∀ k, Aerial.Sends ((X k).outer V) ((Y k).outer V) (Z.outer V)) (T : Tolerance) :
    Prop where
  pair (k : n) : Pair (x k) (y k) z (s k)
  density (hd : 0 < num(κ))
      (hx : ∀ k, 0 < (x k).density) (hy : ∀ k, 0 < (y k).density) (hz : 0 < z.density)
      {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
      (a : ∀ k, ((X k).outer V).Watt) (b : ∀ k, ((Y k).outer V).Watt)
      (c : (Z.outer V).Watt) (f : ∀ k, (a k).gain.Feeds (b k).gain c.gain) :
    DensityCriterion κ T
      (fun k => ((x k).flags _).width hd ((x k).pos (hx k) _) hL hh)
      (fun k => ((y k).flags _).width hd ((y k).pos (hy k) _) hL hh)
      ((z.flags _).width hd (z.pos hz _) hL hh)
      (fun k => (pair k _ _ _ (f k)).tray hL hh.le)

end BoxWindow

end OAI.NumberTheory.Langlands.LatticeModifications
