module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Good
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Air
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.API

/-!
# Passing stations through assembly and landing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle Entangle Reactor ED ED.Code
open scoped Ac

abbrev bay (I J : Type) [Fintype I] [Fintype J] : Col := Col.num (I × J)
abbrev yard (I J : Type) [Fintype I] [Fintype J] : Col := (bay I J).plus (bay I J)
abbrev coreCol (B : Mat) : Col := Col.num (Middle B)

variable {Λ d I J : Type} [Fintype I] [Fintype J] [Phases]
variable {G D : Ac.{0}} [Abel G] [Abel D]
variable {X : Λ → G} {Y : D}
variable {s : ∀ l, K0 →+* Mor (X l) (X l)} {t : K0 →+* Mor Y Y}

def station (c : Config I J) (B : Mat) (L : Keys d)
    (t : K0 →+* Mor Y Y) (z : Scanner d Y) : Station ((bay I J).eval Y) where
  P := sampleP c B L z
  J := sampleJ c B L z
  h := edgeMap c B t

def deckMat (c : Config I J) (B : Mat) (j k : Bool) :
    Matrix (bay I J).pos (bay I J).pos K0 :=
  (Matrix.of (wire B 0 (c.pos j) (c.neg k))).submatrix
    (Col.positions _).symm (Col.positions _).symm

omit [Abel D] in
lemma edge_lin (c : Config I J) (B : Mat) (j k : Bool) :
    edgeMap c B t j k = (bay I J).lin (bay I J) t (deckMat c B j k) :=
  Col.lin_copies ..

omit [Phases] in
private lemma inc_ext {Z : Type} (a b : Incidence Z)
    (r : a.R = b.R) (p : a.P = b.P) (n : a.J = b.J)
    (u : a.T = b.T) : a = b := by cases a; cases b; congr

variable (c : Config I J) (B : Mat) (L : Keys d)
variable (r : ∀ l, Scanner d (X l))

private lemma transit (z : Scanner d Y) (f : Assembly X Y)
    (bot : f (bay I J) ⊥ = ⊥) (top : f (bay I J) ⊤ = ⊤)
    (pair : ∀ u v,
      f (yard I J) (fun l ↦ Sb.prod (u l) (v l)) = (f (bay I J) u).prod (f (bay I J) v))
    (shear : ∀ M u, f (yard I J)
      (fun l ↦ (bip.shear ((bay I J).lin (bay I J) (s l) M)).hom.push (u l)) =
      (bip.shear ((bay I J).lin (bay I J) t M)).hom.push (f (yard I J) u))
    (rows : ∀ (u : I → ∀ l, Sb (CopiesOn (X l) J)),
      f (bay I J) (fun l ↦ batch (fun i ↦ u i l)) =
        batch (fun i ↦ f (Col.num J) (u i)))
    (plus : ∀ j i,
      f (Col.num J) (fun l ↦ r l J (plusQuery c B L j i)) = z J (plusQuery c B L j i))
    (minus : ∀ k i,
      f (Col.num J) (fun l ↦ r l J (minusQuery c B L k i)) = z J (minusQuery c B L k i)) :
    Incidence.lim (f (yard I J)) (fun l ↦ (station c B L (s l) (r l)).furnace) =
      (station c B L t z).furnace := by
  have p j : f (bay I J) (fun l ↦ sampleP c B L (r l) j) = sampleP c B L z j := by
    simpa only [sampleP, plus] using rows (fun i l ↦ r l J (plusQuery c B L j i))
  have n k : f (bay I J) (fun l ↦ sampleJ c B L (r l) k) = sampleJ c B L z k := by
    simpa only [sampleJ, minus] using rows (fun i l ↦ r l J (minusQuery c B L k i))
  apply inc_ext <;> simp only [Station.furnace, station, Incidence.lim, cross, edge_lin]
  · simpa only [bot, top] using! pair ⊥ ⊤
  · funext j
    simpa only [p, bot] using! pair (fun l ↦ sampleP c B L (r l) j) ⊥
  · funext k
    simpa only [n, bot] using! pair ⊥ (fun l ↦ sampleJ c B L (r l) k)
  · funext j k
    rw [← p, ← n, ← pair, ← shear]

lemma Foil.transit {f : Assembly X Y} (hf : Foil s t f) :
    Incidence.lim (f (yard I J)) (fun l ↦ (station c B L (s l) (r l)).furnace) =
      (station c B L t (combine f r)).furnace :=
  Hull.transit _ _ _ _ _ _ (hf.bot _) (hf.top _) (hf.pair _ _) (hf.shear _ _)
    hf.batching (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable [Division] [TorsionData]
variable [Measured D] [LengthComplete D]

lemma Seeded.airworthy {q : Charts Y} {z : Scanner d Y} (seed : Seeded L t z q)
    (ok : c.OK B) :
    Airworthy q (coreCol B) (yard I J) (station c B L t z).furnace := by
  obtain ⟨_, _, _, _, _, s, r, hf, bud, geo, rfl⟩ := seed
  rw [← hf.transit]
  exact hf.airworthy bud (fun l ↦ station c B L (s l) (r l)) (fun l ↦ geo l _ _ ok)

variable [Fintype d] [Measured G] [LengthComplete G]

lemma Matching.transit {k : Grand X Y} {U : UFrame Λ} {z : Scanner d Y}
    {Λ' : Type} {Q : Λ' → Tilt d}
    (m : Matching Q k.land r z) (h : k.Lands s t) (hs : k.Spans U)
    (full : Full L) (ok : c.OK B) (ok' : ∀ l, c.OK (B + toll L (Q l))) :
    Incidence.lim (k.land (yard I J)) (fun l ↦ (station c B L (s l) (r l)).furnace) =
      (station c B L t z).furnace := by
  have o : c.OK (B + toll L 0) := by rwa [toll_zero, add_zero]
  apply Hull.transit _ _ _ _ _ _ (hs.bot _) (hs.top _) (h.pair hs _ _) (h.shear hs _ _)
    (h.batching hs)
  · exact fun j i ↦ m J _ (plus_good full o j i) fun l ↦ plus_good full (ok' l) ..
  · exact fun j i ↦ m J _ (minus_good full o j i) fun l ↦ minus_good full (ok' l) ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
