module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.EnergyCrop
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster

/-!
# Shelf of shallow well sales

API for measuring arbitrary disjoint shallow basins, energizing them,
and granting all-label apartment aperture at a coast.

For an accepted epoch and μ representing the label trace, a Birch
is a shelf of usable recordings ('tells') as verticals on sufficiently
high rigs. Such recordings persist and compose.

All basins have physical units for cap (thus cash means rational times
log p). Slopes multiply the vertical recordings. The aperture for a
coast, at principal width, is uniform in epoch, cap, speed, labels
and the number of disjoint recordings there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Filter

variable {R : Roster} {S : Shape R}

/-- Disjointness sufficient for joint sales. -/
def Basin.Independent {D : Setting R} (b c : Basin D S) : Prop :=
  b.y.Apart c.y ∨ b.y = c.y ∧ Disjoint b.U c.U

def Roster.wellVol (R : Roster) (H : Subgroup R.JAll) : ℝ :=
  R.Haar.real (H : Set R.JAll)

structure Aperture (S : Shape R) where
  rate : S.Coast → ℝ
  pos (y) : 0 < rate y

namespace Ordnance

variable {A : Ordnance S}

def ceiling (A : Ordnance S) : ℝ := A.depth / 4

structure Birch (A : Ordnance S) where
  tells : (X : A.Rig) → VDivR X.farm.param → Basin A.D S → Prop

namespace Birch
variable (p : Birch A)

/-- Composition charges. -/
structure Lot (X : A.Rig) (I : Type) where
  basin : I → Basin A.D S
  d : I → VDivR X.farm.param
  slope : I → ℝ

namespace Lot
variable {X : A.Rig} {I : Type} (l : Lot X I)

def bill [Fintype I] : VDivR X.farm.param := ∑ i, l.slope i • l.d i

structure Fresh : Prop where
  tells (i) : p.tells X (l.d i) (l.basin i)
  different : Pairwise (fun i j => (l.basin i).Independent (l.basin j))

structure Price (e : A.Epoch) (μ : Set A.D.D → ℝ) (a : Aperture S)
    [Fintype I] : Prop where
  pay (w) :
    (e.ledger.crop X).delta A.depth (X.farm.hrz w) 0 l.bill =
      ∑ i, (l.basin i).energy μ R.wellVol (l.slope i)
  rank (w i) :
    (∑ j, A.depth * ((e.ledger.crop X).row j).eval (l.d i) *
      (e.ledger.crop X).load (X.farm.hrz w - X.farm.cl l.bill) j)
        = (l.basin i).cap * (l.basin i).rank μ R.wellVol (l.slope i)
  zone (y) (same : ∀ i, (l.basin i).y = y) (nonneg : ∀ i, 0 ≤ l.slope i)
    (small : ∀ i j k, l.slope i ≤ a.rate y * (l.basin i).w j k) :
    X.farm.hrz S.principal - X.farm.cl l.bill ∈ X.farm.special.gd.weak

end Lot

structure Sells (e : A.Epoch) (μ : Set A.D.D → ℝ) (a : Aperture S) : Prop where
  issues {b : Basin A.D S} : b.Valid → b.Mild A.ceiling →
    ∀ᶠ X in atTop, ∃ d, p.tells X d b
  valid {X d b} : p.tells X d b → b.Valid
  mild {X d b} : p.tells X d b → b.Mild A.ceiling
  pull {X d b} : p.tells X d b → ∀ {Y} (g : X.Arrow Y), p.tells Y (g.transplant.fee d) b
  eff {X d b} : p.tells X d b → VDivR.Eff d
  range {X d b} : p.tells X d b →
    ∀ y : X.farm.param.Touch, A.depth * y.eval d ∈ Set.Icc 0 b.cap
  localizes {X d b f c} : p.tells X d b → p.tells X f c → b.Independent c →
    Disjoint (X.farm.supp d) (X.farm.supp f)
  read {X d b} : p.tells X d b →
    ∀ {F} {C : Scene S F} {t}, A.Active C t →
      ∀ (x : C.Strings) (i), X.M.read X.r t x i d = b.stoneHeight x i
  price {X} {I : Type} [Fintype I] {l : Lot X I} : l.Fresh p → l.Price e μ a

variable {p} {e : A.Epoch} {μ : Set A.D.D → ℝ} {a : Aperture S}
  {X : A.Rig} {I : Type}

namespace Sells
variable (h : p.Sells e μ a)
include h

section One

variable {b : Basin A.D S} {d : VDivR X.farm.param} (hb : p.tells X d b)
include hb

lemma rational : RealCoeff.Rational d := (h.eff hb).rational

lemma nonneg (y : X.farm.param.Touch) : 0 ≤ y.eval d :=
  nonneg_of_mul_nonneg_right (h.range hb y).1 A.positive

private lemma one (s : ℝ) :
    Lot.Price (⟨fun _ => b,fun _ => d,fun _ => s⟩ : Lot X Unit) e μ a :=
  h.price ⟨fun _ => hb, fun _ _ ne => (ne (Subsingleton.elim _ _)).elim⟩

lemma pay (s : ℝ) (w) :
    (e.ledger.crop X).delta A.depth (X.farm.hrz w) 0 (s • d) =
      b.energy μ R.wellVol s := by
  simpa [Lot.bill] using (h.one hb s).pay w

lemma rank (s : ℝ) (w) :
    (∑ j, A.depth * ((e.ledger.crop X).row j).eval d *
      (e.ledger.crop X).load (X.farm.hrz w - X.farm.cl (s • d)) j)
       = b.cap * b.rank μ R.wellVol s := by
  simpa [Lot.bill] using (h.one hb s).rank w ()

lemma zone {s : ℝ} (nonneg : 0 ≤ s) (small : ∀ j k, s ≤ a.rate b.y * b.w j k) :
    X.farm.hrz S.principal - X.farm.cl (s • d) ∈ X.farm.special.gd.weak := by
  simpa [Lot.bill] using (h.one hb s).zone b.y
    (fun _ => rfl) (fun _ => nonneg) (fun _ => small)

end One

variable [Fintype I]

lemma bill_nonneg {l : Lot X I} (hl : l.Fresh p) (nonneg : ∀ i, 0 ≤ l.slope i)
    (y : X.farm.param.Touch) : 0 ≤ y.eval l.bill := by
  rw [Lot.bill,map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul]
  exact mul_nonneg (nonneg i) (h.nonneg (hl.tells i) y)

lemma bill_read {l : Lot X I} (hl : l.Fresh p)
    {F} {C : Scene S F} {t} (ha : A.Active C t) (x : C.Strings) (i) :
    X.M.read X.r t x i l.bill = ∑ j, l.slope j * (l.basin j).stoneHeight x i := by
  rw [Lot.bill,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,h.read (hl.tells j) ha]; rfl

lemma zone_sized {l : Lot X I} (hl : l.Fresh p)
    (y) (same : ∀ i, (l.basin i).y = y) (nonneg : ∀ i, 0 ≤ l.slope i)
    {t : ℝ} (ht : 0 < t)
    (small : ∀ i j k, l.slope i ≤ t * a.rate y * (l.basin i).w j k) :
    X.farm.hrz (t • S.principal) - X.farm.cl l.bill ∈ X.farm.special.gd.weak := by
  let m : Lot X I := {l with slope := fun i => l.slope i / t}
  have b : t • m.bill = l.bill := by
    simp [Lot.bill,m,Finset.smul_sum,smul_smul,mul_div_cancel₀ _ ht.ne']
  rw [← b,map_smul,map_smul,← smul_sub]
  apply X.farm.special.gd.weak.smul_mem ht.le
  exact (h.price (l := m) ⟨hl.tells,hl.different⟩).zone y same
    (fun i => div_nonneg (nonneg i) ht.le)
    (fun i j k => (div_le_iff₀' ht).mpr ((small i j k).trans_eq (mul_assoc ..)))

lemma zone_many {l : Lot X I} (hl : l.Fresh p) (nonneg : ∀ i, 0 ≤ l.slope i)
    {J : Type*} [Fintype J] (spot : I → J) (y : J → S.Coast)
    (coast : ∀ i, (l.basin i).y = y (spot i))
    (t : J → ℝ) (ht : ∀ j, 0 < t j)
    (small : ∀ i j k, l.slope i ≤ t (spot i) * a.rate (y (spot i)) * (l.basin i).w j k)
    {M} (rest : M - X.farm.hrz ((∑ j, t j) • S.principal) ∈ X.farm.special.gd.weak) :
    M - X.farm.cl l.bill ∈ X.farm.special.gd.weak := by
  classical
  let m (u : J) : Lot X {i : I // spot i = u} :=
    ⟨l.basin ∘ Subtype.val,l.d ∘ Subtype.val,l.slope ∘ Subtype.val⟩
  have b : ∑ u, (m u).bill = l.bill := by
    exact Fintype.sum_fiberwise spot (fun i => l.slope i • l.d i)
  rw [← sub_add_sub_cancel M (X.farm.hrz ((∑ j, t j) • S.principal))]
  apply add_mem rest
  rw [Finset.sum_smul,map_sum,← b,map_sum,← Finset.sum_sub_distrib]
  refine sum_mem fun u _ => ?_
  apply h.zone_sized (l:=m u) ⟨fun i => hl.tells i,
    fun _ _ ne => hl.different (fun e => ne (Subtype.ext e))⟩ (y u)
    (fun i => (coast i.val).trans (congrArg y i.property)) (fun i => nonneg i) (ht u)
  rintro ⟨i,rfl⟩
  exact small i

end Sells
end Birch
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
