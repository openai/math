module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker
public import OAI.NumberTheory.Langlands.ED.Code.Deck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Scanner

/-!
# Samples of theta-coordinate data

Finite definition of a sample cut from ratio data, using Lagrange-type
columns.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

open Spindle Hull

variable {C : Ac.{0}}

/-- Data in a piece. `T` shifts widths, `F` the theta ratios, `V` a gauge. -/
structure Bundle (n : Type) (X : C) where
  T : Matrix n n ℤ
  F : Marker.Frames n X
  V : (n → P) → Mor X X

namespace Bundle

variable {X : C} {n : Type}

def basic (F : Marker.Frames n X) : Bundle n X :=
  ⟨0, F, fun _ => aid X⟩

variable [Abel C] [Space C] [Division] [TorsionData] [Phases] [Fintype n]

structure Valid (b : Bundle n X) : Prop where
  symm : b.T.IsSymm
  coordinates : Coordinates b.F
  iso {p} (hp : p ≠ 0) (s) : (b.F p s).IsIso
  v_iso (a) : (b.V a).IsIso
  deck (a) {l} (hl : Periods l) : deck b.T 0 l a • b.V (a+l) = b.V a

end Bundle

namespace Sample

def anchor (d : ℤ) (i : Fin d.toNat) : P :=
  (red_surjective ((Infinite.natEmbedding DeckMod) i.val)).choose

def offset (d : ℤ) (u : P) (i : Fin d.toNat) : P :=
  u + ∑ j ∈ Finset.univ.erase i, anchor d j

variable [Division] [TorsionData]

def weight (d : ℤ) (i : Fin d.toNat) (s : P) :=
  ∏ j ∈ Finset.univ.erase i, thetaFn (s - anchor d j)

variable [Abel C] [Space C] {X Y : C}

abbrev Source (X : C) (d : ℤ) := bipro fun _ : Fin d.toNat => X

def column (F : P → Mor X X) (d : ℤ) (u s : P) : Mor (Source X d) X :=
  bipro.desc (fun i => weight d i s • F (s + offset d u i))

variable {J : Type} [Fintype J]

/-- The gauged sample map. -/
def read (pack : Pack X Y J) (F : P → Mor X X) (d : ℤ) (u : P)
    (v : J → Mor X X) (t : J → P) :
    Mor (Source X d) Y :=
  pack.lift (fun j => column F d u (t j) ≫ₐ v j)

end Sample

namespace Bundle

variable [Abel C] [Space C] [Division] [TorsionData]
variable {X : C} {n J : Type} [Fintype n] [Fintype J]

def twistAt (b : Bundle n X) (q : Query n J) : P :=
  q.u + twist b.T 0 q.p q.a

def map (b : Bundle n X) (q : Query n J) :
    Mor (Sample.Source X (q.actual b.T)) ((Col.num J).eval X) :=
  Sample.read (Col.copies J X) (b.F q.p) (q.actual b.T) (b.twistAt q)
    (fun j => b.V (along q.p q.a (q.pt j))) q.pt

def scanner (b : Bundle n X) : Scanner n X :=
  fun _ _ q => (b.map q).range

omit [Abel C] in
lemma map_proj (b : Bundle n X) (q : Query n J) (j) :
    b.map q ≫ₐ (Col.copies J X).proj j =
      Sample.column (b.F q.p) (q.actual b.T) (b.twistAt q) (q.pt j) ≫ₐ
      b.V (along q.p q.a (q.pt j)) :=
  Pack.lift_proj ..

lemma proj_map (b : Bundle n X) (q : Query n J) (j) (x) :
    (Col.copies J X).proj j (b.map q x) =
      b.V (along q.p q.a (q.pt j))
        (Sample.column (b.F q.p) (q.actual b.T) (b.twistAt q) (q.pt j) x) := by
  rw [← Mor.seq_apply,map_proj,Mor.seq_apply]

omit [Abel C] in
lemma valid_basic [Phases] [PhaseLaws] {F : Marker.Frames n X} (hc : Coordinates F)
    (hi : ∀ p, p ≠ 0 → ∀ s, (F p s).IsIso) :
    (basic F).Valid where
  symm := Matrix.isSymm_zero
  coordinates := hc
  iso := hi _
  v_iso _ := Mor.IsIso.aid _
  deck := by simp [basic]

end Bundle

lemma pack_ext [Abel C] {X Y : C} {J : Type} [Fintype J] (p : Pack X Y J)
    {x y} (h : ∀ j, p.proj j x = p.proj j y) : x = y := by
  rw [← Mor.aid_apply x,← Mor.aid_apply y,← p.total]
  simp only [Mor.sum_apply,Mor.seq_apply,h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
