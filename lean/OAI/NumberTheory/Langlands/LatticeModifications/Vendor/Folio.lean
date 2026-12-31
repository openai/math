module

public import OAI.NumberTheory.Langlands.LatticeModifications.Safe
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Coordinate formulas on the fixed tray
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor

open CategoryTheory.Langlands

open scoped Ac
open Filter

open Supply Dust PIT

variable {K N : Ac.{0}} [Tensor K] [Tensor N]

section

omit [Tensor N] in
/-- Passing from a flat coordinate system to its ordinary page. -/
private lemma template {X Y : N} {ι : Type} [Finite ι] (j : ι) {V : ι → N}
    {inc : Mor X (bipro V)} {retract : Mor (bipro V) X}
    {f : ∀ i, Mor Y (V i)}
    (h : ∀ i, ArrowEq (inc ≫ₐ bipro.proj _ i) (f i))
    (e : inc ≫ₐ retract = aid _) :
    ArrowEq (bipro.lift f ≫ₐ retract) (aid Y) := by
  obtain rfl := (h j).src
  have eq : bipro.lift f = inc := bipro.ext_in (by
    intro i
    rw [bipro.lift_proj, (h i).eq])
  rw [eq, e]
  exact .rfl

variable {w : Weave N Badge} {D : Badges}

private lemma flat (h : w.Flat D) (v : w.Valid D) {A} (ha : A ⊆ D) :
    ArrowEq (w.ordinary A) (aid (w.b.v A)) :=
  template (Bits.top _) (h A ha) (v.split ⟨ha, Finset.empty_subset _, by simp⟩)

private lemma first {A : Badges} {G : Finset Badges}
    (a : A = ∅) (g : G = ∅)
    {X : Mor (tUnit N) (w.b.v A)}
    {u : Mor (tUnit N) (w.car G)}
    (hx : ArrowEq X w.b.unit)
    (hu : ArrowEq u w.r.book.unit) :
    ArrowEq
      (bipro.lift (fun _ : Bits G => (tLUnit _).inv ≫ₐ X ⊗ₐ u) ≫ₐ w.retract ⟨A,G⟩)
      (w.b.unit ≫ₐ w.ordinary ∅) := by
  subst A G
  erw [hx.eq, hu.eq, Weave.ordinary, ← Mor.seq_assoc, tLUnit_tUnit,
    ← wr_seq_wl, ← Mor.seq_assoc, ← tRUnit_inv_nat, Mor.seq_assoc]
  rw [bipro.seq_lift]
  exact .rfl

lemma first_unit (T : Tray) (w : Weave N Badge) :
    ArrowEq (T.weaveBook w).unit (w.b.unit ≫ₐ w.ordinary ∅) :=
  first T.base_empty T.dust_empty
    (Book.pull_unit _ _ _) (Book.pull_unit _ _ _)

end

/-- Data in the bridge fingerprints we need after fixing the inventory on
the new side, making the actual grade/endpoints non-uniform. -/
structure Folio (E : Costumer K) (T : Tray) (G : TFun K N) where
  d : Chart (E.mill T) G
  r : Graded N Grade
  bill (A : Tokens) : Mor (G (E.currency T A)) (r.v (deg A))
  deposit (g) : Mor (r.v g) (G (E.collect T g))
  withdraw (g) : Mor (G (E.collect T g)) (r.v g)

variable {E : Costumer K} {T : Tray} {G : TFun K N}

structure Folio.Sound (p : Folio E T G) : Prop where
  names : T.Names
  skip (g) : ¬ IsDeg T.kit.tokens g → IsZeroA (p.r.v g)
  obj {A} : A ⊆ T.kit.tokens → p.d.weave.v (T.cell A) = p.r.v (deg A)
  mul {A B C} (h : deg A + deg B = deg C) (s : C ⊆ T.kit.tokens) :
    ArrowEq (p.d.weave.mult (T.cell A) (T.cell B) (T.cell C)) (p.r.mul h)
  unit : ArrowEq (p.d.book.unit ≫ₐ p.d.weave.ordinary ∅) p.r.unit.hom
  plain {A : Tokens} : A ⊆ T.kit.tokens → A.Plain →
    ArrowEq (p.d.π (T.base A) ≫ₐ p.d.weave.ordinary (T.base A)) (p.bill A)
  deposit {A} : A ⊆ T.kit.tokens →
    ArrowEq (p.d.stow (T.cell A)) (p.deposit (deg A))
  withdraw {A} : A ⊆ T.kit.tokens →
    ArrowEq (p.d.draw (T.cell A)) (p.withdraw (deg A))
  retract (g) : p.deposit g ≫ₐ p.withdraw g = aid _

variable {S : Script} {x : Costume E S}

@[instance_reducible] def folio (T : Tray) (x : Costume E S) (a : S.Record) :
    Folio E T x.wire where
  d := x.chart {a with tray := T}
  r := x.gear a
  bill := x.billAt a T
  deposit := x.deposit a T
  withdraw := x.withdraw a T

lemma folio_sound [ChartKit] (r : x.Ready) {a : S.Record} (s : a.Sound) (h : T = a.tray) :
    (folio T x a).Sound := by
  subst T
  have b := r.safe s
  refine ⟨b.names, ?_, fun ha => (b.agrees.obj ha).symm, ?_, ?_, ?_,
    fun ha => (b.deposit ha).symm, fun ha => (b.withdraw ha).symm, b.split⟩
  · intro g hg
    change IsZeroA ((x.gear a).v g)
    rw [b.focused g hg]
    exact .zero _
  · intro A B C hi hc
    have e := b.agrees.mul (deg_cat hi) hc
    simp only [Graded.book, dite_eq_left hi] at e
    exact e.symm
  · refine (first_unit a.tray (x.weave a)).symm.trans (b.agrees.unit.symm.trans ?_)
    simp only [Graded.book]
    exact castArrow_arrowEq ..
  · intro A ha p
    have f := flat (r.flat a s) b.valid.signed (s.names.base_sub ha)
    refine ((ArrowEq.rfl).seq f).trans ?_
    erw [Mor.seq_aid]
    change ArrowEq _ (x.billAt a a.tray A)
    rw [Costume.billAt_self]
    exact (r.bill_arrowEq s ha p).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Vendor
