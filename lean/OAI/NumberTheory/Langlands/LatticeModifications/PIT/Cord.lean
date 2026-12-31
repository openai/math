module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Windlass
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Freight

/-!
# Horizontal change at a common marker

Moving between sacks and marked sheets. As a convenience, derive
the common-marker result for marked sheets from `HorizontalLaw`,
ensuring the intermediate sacks all project to marked sheets, with
marker and mass unchanging. As in that law, assume the markers are
independently qualified to use (e.g. normal stamps) since a marked
sheet could have no terms at all.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT

open Supply

variable {I D : Type} {s : Station I} {M : Machine I}
variable {m : I → Marker} {x : Qty} {c : ℝ} {p : Sheet M.N D}

/-- A high marker eligible at the station, independently of any word. -/
structure Station.Inked (s : Station I) (m : I → Marker) : Prop where
  mark : ∀ᶠ i in s.U.f, (m i).For s.F ∧ s.Gate (m i)
  allowed : Allowed s.U s.K s.F (fun i => (m i).word)
  spare : RoleSpare s.U (fun i => (m i).word)

lemma Stamp.Normal.inked {v : Stamp M} (a : v.Normal s) : s.Inked v.mark :=
  ⟨a.mark, a.allowed, a.spare⟩

lemma Marked.inked (a : Marked s m p)
    (h : ∀ᶠ i in s.U.f, Nonempty (p.box i).idx) : s.Inked m := by
  have g : ∀ᶠ i in s.U.f, (m i).word ⊆ p.box.use i := by
    filter_upwards [a.badge, h] with i b ⟨j⟩
    exact (b.1 j).subset.trans (p.box.subset_use i j)
  exact ⟨a.badge.mono fun _ b => b.2, a.allowed.mono g, a.regular.spare.mono g⟩

namespace Sack

def ofSheet (m : I → Marker) (p : Sheet M.N D) : Sack M :=
  ⟨p.box, p.tag.year, fun i _ => m i⟩

variable {b : Sack M}

lemma ofSheet_mono : (ofSheet m p).Mono s m := .of_forall fun _ _ => rfl

lemma ofSheet_valid (a : Marked s m p) (h : HasMass s m p.box c) :
    (ofSheet m p).Valid s p.tag.width c where
  approaches := a.approaches
  allowed := a.allowed
  spare := a.regular.spare
  term := by
     filter_upwards [a.term, a.badge] with i t g j
     exact ⟨(t j).1, (t j).2, g.1 j, g.2.1.1, g.2.2⟩
  converges := Tendsto.congr' ofSheet_mono.mass.symm h

lemma ofSheet_fits {Y} (hm : s.Inked m)
    (bef : s.Before Y (fun i => (m i).word))
    (d : ∀ᶠ i in s.U.f, Disjoint (p.box.use i) (Y i)) :
    (ofSheet m p).FitsMono s Y m where
  fit := (d.and bef).mono fun _ h => ⟨h.1, fun _ => h.2⟩
  mono := ofSheet_mono
  ok := (hm.mark.and bef).mono fun _ h => ⟨h.1.1.1, h.1.2, h.2⟩
  allowed := hm.allowed
  spare := hm.spare

lemma Valid.hasMass (a : b.Valid s x c) (h : b.Mono s m) : HasMass s m b.box c :=
  a.converges.congr' h.mass

lemma Valid.marked (a : b.Valid s x c) (h : b.Mono s m) (hm : s.Inked m)
    (q : b.Serene s) (d : D) : Marked s m ⟨b.box, ⟨x, b.year, d⟩⟩ where
  approaches := a.approaches
  allowed := a.allowed
  term := a.term.mono fun _ t j => ⟨(t j).1, (t j).2.1⟩
  regular := ⟨a.spare, q⟩
  badge := by
    filter_upwards [a.term, h, hm.mark] with i t e f
    exact ⟨fun j => (e j) ▸ (t j).2.2.1, f⟩
  mass := bounded_above (a.hasMass h)

/-- Invariants to tack onto `Windlass`. -/
structure Cord (s : Station I) (m : I → Marker) (x : Qty) (c : ℝ) (b : Sack M) : Prop where
  mono : b.Mono s m
  hasMass : HasMass s m b.box c
  marked {D : Type} (d : D) : Marked s m ⟨b.box, ⟨x, b.year, d⟩⟩

lemma Windlass.with_property {Y r P Q} {a : Sack M} (w : Windlass s x c Y r P a b)
    (h : ∀ z : Sack M, z.Valid s x c → z.Fit s Y → P z → Q z) :
    Windlass s x c Y r Q a b := by
  induction w with
  | step f a1 a2 ap b1 b2 bp l =>
     exact .step f a1 a2 (h _ a1 a2 ap) b1 b2 (h _ b1 b2 bp) l
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

end Sack
open Sack

variable {D' : Type} {q : Sheet M.N D'} {r : Region M}

lemma HorizontalLaw.cord {Y}
    (law : HorizontalLaw s M) (hm : s.Inked m) (bank : BankZone s.U r)
    (ay : Allowed s.U s.K s.F Y) (oy : s.Open Y) (bef : s.Before Y (fun i => (m i).word))
    (a : Marked s m p) (ac : HasMass s m p.box c) (ax : p.tag.width = x)
    (da : ∀ᶠ i in s.U.f, Disjoint (p.box.use i) (Y i))
    (b : Marked s m q) (bc : HasMass s m q.box c) (bx : q.tag.width = x)
    (db : ∀ᶠ i in s.U.f, Disjoint (q.box.use i) (Y i)) :
    Windlass s x c Y r (Cord s m x c) (ofSheet m p) (ofSheet m q) := by
  have w := (law Y ay oy r bank (x := x) (c := c) (ofSheet m p) (ofSheet m q)
    (ax ▸ ofSheet_valid a ac) (bx ▸ ofSheet_valid b bc)
    m m (ofSheet_fits hm bef da) (ofSheet_fits hm bef db)).1 rfl
  apply w.with_property
  rintro z v _ ⟨h, u⟩
  have high : High s m := hm.mark.mono fun _ f => f.1.2.1
  exact ⟨h, v.hasMass h, v.marked h hm (u high a.regular.regular b.regular.regular)⟩

lemma HorizontalLaw.cord_empty
    (law : HorizontalLaw s M) (hm : s.Inked m) (bank : BankZone s.U r)
    (a : Marked s m p) (ac : HasMass s m p.box c) (ax : p.tag.width = x)
    (b : Marked s m q) (bc : HasMass s m q.box c) (bx : q.tag.width = x) :
    Windlass s x c (fun _ => ∅) r (Cord s m x c) (ofSheet m p) (ofSheet m q) :=
  law.cord hm bank .empty ⟨.empty, .of_forall fun _ => Tokens.regular_empty⟩
    (.of_forall fun _ => Kit.empty_before _ _)
    a ac ax (.of_forall fun _ => Finset.disjoint_empty_right _)
    b bc bx (.of_forall fun _ => Finset.disjoint_empty_right _)

end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
