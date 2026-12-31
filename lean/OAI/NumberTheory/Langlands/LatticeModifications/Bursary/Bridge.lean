module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Hop
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Square
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix

/-! # Bridge to strict signed cuts in marker fog -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bursary

open Supply PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {s : Station I} {y : Qty} {m : I → Marker} {A B D Y : I → Tokens}
variable {f : Coins M D} {g : Coins M Y}
variable [Serre.Available.{0}] {P : Plate p}

abbrev purse (s : Station I) (p : Lamps M) (m : I → Marker) : Fog I :=
  ⟨s.U,fun i => (p i).film,s.unit m,fun i => (s.s i).unit_pos _⟩

theorem even_iff {X : ∀ i, (p i).C} {U V : ∀ i, Sb (X i)} :
    EvenBle s p m U V ↔ (purse s p m).fuse.cut U = (purse s p m).fuse.cut V := by
  rw [le_antisymm_iff, Fog.cut_le,Fog.cut_le]
  rfl

abbrev bill (s : Station I) (p : Lamps M) (m : I → Marker) (A : I → Tokens) :=
  (purse s p m).fuse.obj (fun i => (p i).eval (M.V i (A i)))

def arrow (s : Station I) (p : Lamps M) (m : I → Marker)
    (A B : I → Tokens) (f : Coins M D) : Mor (bill s p m A) (bill s p m B) :=
  (purse s p m).fuse.map fun i => (p i).eye.map (put M i (A i) (D i) (B i) (f i))

theorem diamond {C E : I → Tokens}
    (ab : LoanHop s y m A B f) (ac : LoanHop s y m A C g)
    (be : LoanHop s y m B E g) (ce : LoanHop s y m C E f) (j : Across f g) :
    arrow s p m A B f ≫ₐ arrow s p m B E g =
    arrow s p m A C g ≫ₐ arrow s p m C E f := by
  unfold arrow
  rw [← Fuse.map_seq,← Fuse.map_seq]
  apply Fog.map_congr
  filter_upwards [ab.join,ac.join,be.join,ce.join,
    ab.fits.disj,ac.fits.disj,be.fits.disj,ce.fits.disj] with i a b c d u v w x
  rw [← (p i).eye.map_seq,← (p i).eye.map_seq,square ⟨u,a⟩ ⟨v,b⟩ ⟨w,c⟩ ⟨x,d⟩ (j i)]

variable [OpenWater]

theorem LoanHop.iso (u : LoanHop s y m A B f) (b : Aboard s p) :
    (arrow s p m A B f).IsIso := by
  rw [Mor.isIso_iff, arrow,Fog.map_monic_iff,Fog.map_epic_iff]
  obtain ⟨h,k⟩ := u.left.vacancy b u.tender u.fits f u.coin
  constructor
  · refine Tendsto.congr' ?_ h
    filter_upwards [u.join] with i e
    erw [Fog.cost,← e]
    rfl
  · refine Tendsto.congr' ?_ k
    filter_upwards [u.join] with i e
    erw [Fog.cost,← e]
    rfl

def price (s : Station I) (m : I → Marker) (P : Plate p)
    (A : I → Tokens) (r : ∀ i, Slip M i) : Sb (bill s p m A) :=
  (purse s p m).fuse.cut fun i => P.signed i (A i) (r i)

/-- Gentle width is on the strict side. -/
def Above (s : Station I) (y : Qty) (A : I → Tokens) :=
  ∀ᶠ i in s.U.f, y ≤ (A i).width

omit [Serre.Available] [OpenWater] in
theorem LoanHop.above (u : LoanHop s y m A B f) (a : Above s y A) :
    Above s y B := by
  filter_upwards [u.join,a,u.tender.width.le,u.fits.disj] with i e l k d
  rw [← e,Tokens.width_union d]
  exact l.trans (fun c => le_add_of_nonneg_right (k c))

/-- Strict prices are carried, from the existing squeezing machinery. -/
theorem LoanHop.strict (u : LoanHop s y m A B f)
    (b : Aboard s p) (h : Squeeze s y y P P)
    (a : Above s y A) {r t} (n : Auth s A r) (k : Auth s B t) :
    (arrow s p m A B f).push (price s m P A r) = price s m P B t := by
  have l := u.left.strict b.toAdjusted a
  have rgt := u.right.strict b.toAdjusted (u.above a)
  have de : ∀ᶠ i in s.U.f, deg (A i) + deg (D i) = deg (B i) := by
    filter_upwards [u.join,u.fits.disj] with i e d
    rw [← e,deg_union d]
  rw [arrow,price,price,← Fuse.cut_push, ← even_iff]
  refine ⟨(b.sail.tight h).put b.full l rgt u.left.spare u.right.spare de f n k,?_⟩

  have cov := b.sail.coversVacant f u.tender.allowed u.tender.spare u.tender.width
    (b.sail.vacant f (u.tender.floater u.coin)) y P h
  have other : Auth s (fun i => A i ∪ D i) t := by
    filter_upwards [u.join,k] with i e g
    rw [e]; exact g
  refine Tendsto.congr' ?_ (cov A m l u.left.spare u.fits r t n other)
  filter_upwards [u.join] with i e
  rw [← e]

def receipts (M : Machine I) (A : I → Tokens) (i : I) :=
  Office.file M i (A i)

def pre (s : Station I) (m : I → Marker) (P : Plate p)
    (A B : I → Tokens) (f : Coins M D) : Sb (bill s p m A) :=
  (arrow s p m A B f).pull (price s m P B (receipts M B))

namespace LoanHop

variable (b : Aboard s p) (h : Squeeze s y y P P)
include b h

theorem pre_of_above (ab : LoanHop s y m A B f)
    (ha : Above s y A) {r} (v : Auth s A r) :
    pre s m P A B f = price s m P A r := by
  rw [pre,← ab.strict (t := receipts M B) b h ha v (b.wealth.file ab.right.nonneg),
    (ab.iso b).monic.pull_push]

theorem carry_pre (ab : LoanHop s y m A B f)
    (v : Advance s B (Bursary.need y A) Y) (c : Coined s g) (j : Across f g) :
    (arrow s p m A B f).push (pre s m P A (fun i => A i ∪ Y i) g) =
    pre s m P B (fun i => B i ∪ Y i) g := by
  have va := v.smaller ab.mono (.of_forall fun _ => le_rfl)
  have ac := ab.left.hop va.toTender (va.fits ab.left) c
  have be := ab.right.hop v.toTender (v.fits ab.right) c
  have ce := ab.add v.toTender be.fits
  apply (be.iso b).monic.push_injective
  rw [pre,pre,(be.iso b).epic.push_pull,← Mor.seq_push,
    diamond ab ac be ce j, Mor.seq_push,(ac.iso b).epic.push_pull]

  exact ce.strict b h (va.le ab.left) (b.wealth.file ce.left.nonneg)
    (b.wealth.file ce.right.nonneg)

theorem same_pre (ab : LoanHop s y m A B f) (hb : Above s y B)
    (v : Advance s B (Bursary.need y A) Y) (c : Coined s g) (j : Across f g) :
    pre s m P A (fun i => A i ∪ Y i) g = pre s m P A B f := by
  have be := ab.right.hop v.toTender (v.fits ab.right) c
  apply (ab.iso b).monic.push_injective
  rw [carry_pre b h ab v c j,
    be.pre_of_above b h hb (r := receipts M B) (b.wealth.file ab.right.nonneg),
    pre,(ab.iso b).epic.push_pull]

end LoanHop

end OAI.NumberTheory.Langlands.LatticeModifications.Bursary
