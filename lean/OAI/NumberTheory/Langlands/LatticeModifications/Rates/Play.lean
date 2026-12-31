module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Rows
public import OAI.ArithmeticGeometry.Langlands.AinfBoxDefs
public import OAI.NumberTheory.Langlands.Digit.Period

/-!
# Circuits billing mixed columns

Auxiliary to Paper 4 §§36–37,40 (in particular the column rule, insertion
operations). Rather than sorting a whole circuit of heatings, account
exactly for the change in bill and for the available precision after each
move. Binary move on *two* rows. Multi-row moves and feedback through
the output of a previous operation will be implemented via composition.

This file: the rules and the statement of the correctness theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open ArithmeticGeometry.Langlands

open Digit
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "R" => AinfC p
variable {V : Type*} [AddCommGroup V] [Module (AinfC p) V]
local notation "Lat" => Submodule R V
variable {ι : Type*}

/-- Shift down by a bracket. -/
def sink (q : ℚ) (U : Lat) : Lat :=
  U.map (boxBracket p q • LinearMap.id)

/-- Real version (`t` in depth log units). -/
def floorLat (t : ℝ) (U : Lat) : Lat :=
  ⨆ q : ℚ, ⨆ (_ : t ≤ q * logP p), sink q U

/-- Product column array. -/
def columns (L : ι → Lat) : Submodule R (ι → V) :=
  Submodule.pi Set.univ L

/-- Fee: colength times scale, through temperatures `t`.
`s=exp u` is the positive scale in this fiber, converting log depth
to temperature. Thus bracket at `q ≥ 0` corresponds to temperature
`s * (q * logP p)`. Intended for use when finite. -/
def columnFee (s : ℝ) (U : ι → Lat) (M : Submodule R (ι → V)) (t : ι → ℝ) : ℝ :=
  s * boxGap p (columns U) (M ⊔ columns (fun i ↦ floorLat (t i / s) (U i)))

variable (p V) in
/-- Description of the through-profile in a row after heating. -/
@[ext]
structure Tile where
  /-- Current temperature -/
  t : ℝ
  /-- Current profile (measured inside a fixed upper bound) -/
  L : Lat
  /-- Available precision, also in temperature units -/
  w : ℝ

/-- Discard precision or switch profile, preserving the remaining precision. -/
structure Tile.Weakens (s : ℝ) (U : Lat) (x y : Tile p V) : Prop where
  temp : x.t = y.t
  width : y.w ≤ x.w
  eq {q : ℚ} (hq : 0 ≤ q) (hw : q = 0 ∨ s * (q * logP p) < y.w) :
    x.L ⊔ sink q U = y.L ⊔ sink q U

theorem Tile.Weakens.refl (s : ℝ) (U : Lat) (x : Tile p V) : Tile.Weakens s U x x :=
  ⟨rfl, le_rfl, fun _ _ ↦ rfl⟩

/-- A profile saturated against brackets, with linear index. -/
structure Rail (U L : Lat) (index : ℝ) : Prop where
  le : L ≤ U
  clear {x : V} (q : ℚ) (hx : x ∈ U) : boxBracket p q • x ∈ L → x ∈ L
  finite (q : ℚ) : boxOut p U (L ⊔ sink q U) ≠ ∞
  gap {q : ℚ} (hq : 0 ≤ q) : boxGap p U (L ⊔ sink q U) = q * logP p * index

/-- One-row heat step. -/
structure HeatStep (U : Lat) (x y : Tile p V) (index δ : ℝ) : Prop where
  temp : y.t = x.t + δ
  eq : y.L = x.L
  nonneg : 0 ≤ δ
  rail : Rail U x.L index
  width : δ + y.w ≤ x.w
  strict : δ < x.w

variable [Module ℚ V]

/--
Comparator. Pure column algebra with no width/temperature assumptions.
`C` = carry, `H` = helper. Shear helper += a * carry.
`loss` in log units (not temperature).
-/
structure Comparator (Uc Uh C H C' H' : Lat) (a : ℚ) (index loss : ℝ) : Prop where
  map : Uc.map (a • LinearMap.id) ≤ Uh
  carry : C ≤ Uc
  meet : C' = C ⊓ H.comap (a • LinearMap.id)
  contain : H ⊔ C.map (a • LinearMap.id) ≤ H'
  rail : Rail Uh H' index
  finite : boxOut p H' (H ⊔ C.map (a • LinearMap.id)) ≠ ∞
  gap : boxGap p H' (H ⊔ C.map (a • LinearMap.id)) = loss
  cover {q : ℚ} (hq : loss < q * logP p) :
    sink q H' ≤ H ⊔ C.map (a • LinearMap.id)

/--
Two-row move: comparator followed by heating helper by `δ`.
Split after heating in the sense of exact coincidence with independent
columns through output precisions.
-/
structure MoveStep (s : ℝ) (Uc Uh : Lat) (c h c' h' : Tile p V)
    (a : ℚ) (index loss δ : ℝ) : Prop where
  tie : c.t = h.t
  temp_c : c'.t = c.t
  temp_h : h'.t = h.t + δ
  cmp : Comparator Uc Uh c.L h.L c'.L h'.L a index loss
  carry : c'.w + s * loss ≤ δ
  hot : s * loss < δ
  width : δ + h'.w ≤ min c.w h.w
  strict : δ < min c.w h.w

/-- Just the shear without heating, but lose all precision on these two rows. -/
structure DropStep (Uc Uh : Lat) (c h c' h' : Tile p V) (a : ℚ) : Prop where
  tie : c.t = h.t
  temp_c : c'.t = c.t
  temp_h : h'.t = h.t
  map : Uc.map (a • LinearMap.id) ≤ Uh
  carry : c'.L ≤ Uc
  helper : h'.L ≤ Uh
  width_c : c'.w ≤ 0
  width_h : h'.w ≤ 0

variable [Fintype ι] [DecidableEq ι]

/--
Mixed-column circuit derivation.
Fixed scale and upper bounds per row.
Arguments:
* start tiles
* finish tiles
* row matrix (so acts on LEFT)
* fee increment (temperature units)
-/
inductive Play (s : ℝ) (U : ι → Lat) :
    (ι → Tile p V) → (ι → Tile p V) → Matrix ι ι ℚ → ℝ → Prop where
  | weaken {x y : ι → Tile p V} (h : ∀ i, Tile.Weakens s (U i) (x i) (y i)) :
      Play s U x y 1 0
  | heat {x y : ι → Tile p V} (i : ι) {r δ : ℝ}
      (h : HeatStep (U i) (x i) (y i) r δ)
      (same : ∀ k, k ≠ i → x k = y k) :
      Play s U x y 1 (δ * r)
  | move {x y : ι → Tile p V} {i j : ι} {a : ℚ} {r d δ : ℝ}
      (ne : i ≠ j)
      (h : MoveStep s (U i) (U j) (x i) (x j) (y i) (y j) a r d δ)
      (same : ∀ k, k ≠ i → k ≠ j → x k = y k) :
      Play s U x y (Matrix.transvection j i a) (δ * r + s * d)
  | drop {x y : ι → Tile p V} {i j : ι} {a : ℚ}
      (ne : i ≠ j)
      (h : DropStep (U i) (U j) (x i) (x j) (y i) (y j) a)
      (same : ∀ k, k ≠ i → k ≠ j → x k = y k) :
      Play s U x y (Matrix.transvection j i a) 0
  | trans {x y z P Q a b} (h : Play s U x y P a) (g : Play s U y z Q b) :
      Play s U x z (Q * P) (a + b)

theorem Play.refl (s : ℝ) (U : ι → Lat) (x : ι → Tile p V) : Play s U x x 1 0 :=
  .weaken fun _ ↦ .refl ..

/-- Correctness of the circuit rules (modular API). -/
class PlayAPI : Prop where
  fee {p : ℕ} [Fact p.Prime]
    {V : Type} [AddCommGroup V] [Module (AinfC p) V] [Module ℚ V]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : ℝ} {U : ι → Submodule (AinfC p) V} {x y P c}
    (h : Play s U x y P c) (hs : 0 < s)
    (hz : ∀ i, (x i).t = 0) (le : ∀ i, (x i).L ≤ U i) :
    columnFee s U ((columns (fun i ↦ (x i).L)).map (rows (AinfC p) P))
      (fun i ↦ (y i).t) = c

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
