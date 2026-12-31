module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Spectrum

/-! # Comparing a billed script against WK relations on other rigs -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster

open AG Space Mint Stars Ordnance Filter _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S} [ReelBase R]
  {i : R.I} {X Y : A.Rig} {s : Seat (rig X)}

variable {σ : Type} [Finite σ] {d : Dial S σ} {j : ℕ}


universe u v

abbrev pixel (s : Seat (rig X)) : X.farm.special.gd.Pixel :=
  ⟨_,s.closed,s.stable⟩

abbrev deskAt (d : Dial S σ) (X : A.Rig) := (A.chamber d).qr X

abbrev relay (b : A.Body) (hd : d.Valid) (r : X.Arrow Y) :
    (deskAt d X).desk.Hom (deskAt d Y).desk :=
  r.transfer b (chamber_valid b hd) True.intro

/-- A script represents this Ledger value. -/
def Represents (d : Dial S σ) (X : A.Rig) (j : ℕ)
    (p : (deskAt d X).desk.Script) (g : Ledger A i) :=
  ∃ (t : Seat (rig X)) (x : t.node.K),
    t.cap ⊆ X.heath i ∧
    Air X t (fun m => m x) g ∧
    (A.chamber d).Newser (z := pixel t) j x p

/-- A value on the Ledger admits this formula on this carrier.
That is: this is a WK formula for a class combination
broadcasting that value. -/
def BroadcastFormula (d : Dial S σ) (X : A.Rig) (j : ℕ)
    (r : List (deskAt d X).E) (p : (deskAt d X).desk.Poly) (g : Ledger A i) :=
  ∃ (t : Seat (rig X)) (ι : Type v) (_ : Fintype ι)
    (x : ι → t.node.K) (b : ι → ℂ),
    t.cap ⊆ X.heath i ∧
    Air X t (fun m => ∑ k, b k * m (x k)) g ∧
    t.node.BalanceOn (deskAt d X).H j ((deskAt d X).whereAll r) x b p

/-- If scripts on various rigs (at common charge degree) represent Ledger
values, and there's a WK formula for a linear combination of those values
(possibly on a different rig), then after refinement that formula
holds on the original scripts. In detail:

* We price for a carrier given by a nonempty list of depths at `X`.
* On any sufficiently high rig `Z`, choose arrows to it.
* Transfer scripts and formula along those respective arrows.
* Then that formula holds for those scripts on that carrier.
-/
def OnAir (A : Ordnance S) (b : A.Body) :=
  ∀ {σ : Type} [Finite σ] {d : Dial S σ} (hd : d.Valid)
    {X : A.Rig} {κ : Type u} [Fintype κ] {i : R.I} {j : ℕ}
    {Y : κ → A.Rig} {q : ∀ k, (deskAt d (Y k)).desk.Script}
    {g : κ → Ledger A i} {c : κ → ℂ} {r p},
    (∀ k, Represents d (Y k) j (q k) (g k)) →
    r ≠ [] →
    BroadcastFormula.{v} d X j r p (∑ k, c k • g k) →
    ∀ᶠ Z : A.Rig in atTop, ∀ (u : X.Arrow Z) (a : ∀ k, (Y k).Arrow Z),
      (deskAt d Z).desk.SumFormula (fun k => (relay b hd (a k)).script (q k)) c
        (r.map (relay b hd u).depth) ((relay b hd u).poly p)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
