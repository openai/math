module

public import OAI.NumberTheory.Langlands.AbelSbBasic
public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.Langlands.Fit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Radial currents on slots

## Constant transport of subspaces along a line of isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac

variable {C : Ac.{0}} [Abel C] {X Y : ℝ → C}

/-- Transport along a real parameter; all maps are isomorphisms. -/
structure Current (X : ℝ → C) where
  f (u w : ℝ) : Mor (X w) (X u)
  iso {u w} : u ≤ w → (f u w).IsIso
  trans {u v w} : u ≤ v → v ≤ w → f v w ≫ₐ f u v = f u w

namespace Current

variable (j : Current X)

def Carries (x : ∀ w, Sb (X w)) : Prop :=
  ∀ ⦃u w⦄, u ≤ w → (j.f u w).push (x w) = x u

def Commutes (k : Current X) : Prop :=
  ∀ {a b c d}, a ≤ b → a ≤ c → b - a = d - c →
    k.f b d ≫ₐ j.f a b = j.f c d ≫ₐ k.f a c

def Natural (k : Current Y) (g : ∀ w, Mor (X w) (Y w)) : Prop :=
  ∀ {u w}, u ≤ w → g w ≫ₐ k.f u w = j.f u w ≫ₐ g u

def strand (a : ℝ) (x : Sb (X a)) (w : ℝ) : Sb (X w) :=
  if a ≤ w then (j.f a w).pull x else (j.f w a).push x

theorem push_self (a : ℝ) (x : Sb (X a)) : (j.f a a).push x = x := by
  apply (j.iso le_rfl).monic.push_injective
  rw [← Mor.seq_push, j.trans le_rfl le_rfl]

theorem through {a w} (x : Sb (X a)) (h : a ≤ w) :
    (j.f a w).push (j.strand a x w) = x := by
  rw [strand, ite_eq_left h, (j.iso h).epic.push_pull]

@[simp] theorem strand_self (a) (x : Sb (X a)) : j.strand a x a = x := by
  simpa only [j.push_self] using j.through x le_rfl

theorem carries_strand (a) (x : Sb (X a)) : j.Carries (j.strand a x) := by
  intro u w h
  by_cases k : a ≤ u
  · apply (j.iso k).monic.push_injective
    rw [← Mor.seq_push, j.trans k h, j.through _ (k.trans h), j.through _ k]
  have hu := le_of_not_ge k
  nth_rw 2 [strand]
  rw [ite_eq_right k]
  by_cases l : a ≤ w
  · rw [← j.trans hu l, Mor.seq_push, j.through _ l]
  · rw [strand, ite_eq_right l, ← Mor.seq_push, j.trans h (le_of_not_ge l)]

variable {j}
variable {x : ∀ w, Sb (X w)}

theorem throughout {p : ℝ → Prop}
    (tr : ∀ {u w : ℝ}, u ≤ w → (p w ↔ p u)) (h : ∃ w, p w) (u : ℝ) : p u := by
  obtain ⟨w,hw⟩ := h
  rcases le_total u w with e | e
  · exact (tr e).mp hw
  · exact (tr e).mpr hw

theorem Carries.pull (h : j.Carries x) {u w} (k : u ≤ w) :
    (j.f u w).pull (x u) = x w := by
  rw [← h k, (j.iso k).monic.pull_push]

theorem Carries.equal (h : j.Carries x) {y} (hy : j.Carries y)
    (same : ∃ w, x w = y w) (u : ℝ) : x u = y u := by
  refine throughout (p := fun w => x w = y w) (fun {v w} e => ?_) same u
  rw [← (j.iso e).monic.push_injective.eq_iff, h e, hy e]

theorem Carries.push (h : j.Carries x) {k : Current Y}
    {g} (n : j.Natural k g) : k.Carries fun w => (g w).push (x w) := by
  intro u w e
  rw [← Mor.seq_push, n e, Mor.seq_push, h e]

theorem Carries.back (h : j.Carries x) {k : Current Y}
    {g} (n : k.Natural j g) : k.Carries fun w => (g w).pull (x w) := by
  intro u w e
  apply (k.iso e).epic.pull_injective
  rw [(k.iso e).monic.pull_push, ← Mor.seq_pull, ← n e, Mor.seq_pull, h.pull e]

/-- To be constant along a commuting current, enough to verify every
decrement at a single point. -/
theorem Carries.change (h : j.Carries x) {k} (c : j.Commutes k)
    (wide : ∀ d : ℝ, 0 ≤ d → ∃ w, (k.f w (w+d)).push (x (w+d)) = x w) :
    k.Carries x := by
  suffices hh : ∀ d : ℝ, 0 ≤ d → ∀ w, (k.f w (w+d)).push (x (w+d)) = x w by
    intro u w e
    rw [show w = u+(w-u) by simp]
    exact hh _ (sub_nonneg.mpr e) u
  intro d hd
  refine throughout (fun {u w} e => ?_) (wide d hd)
  have ed : u+d ≤ w+d := by gcongr
  rw [← (j.iso e).monic.push_injective.eq_iff, h e, ← Mor.seq_push,
    c (c := u+d) e (by simpa) (by simp), Mor.seq_push, h ed]

/-- If given a coherent family at broad widths, continuation returns it there. -/
theorem strand_match {S : ℝ → Prop}
    (h : ∀ {u w}, S u → S w → u ≤ w → (j.f u w).push (x w) = x u)
    {a w} (ha : S a) (hw : S w) : j.strand a (x a) w = x w := by
  by_cases e : a ≤ w
  · apply (j.iso e).monic.push_injective
    rw [j.through _ e, h ha hw e]
  · rw [strand, ite_eq_right e, h hw ha (le_of_not_ge e)]

theorem Carries.inf (h : j.Carries x) {y} (hy : j.Carries y) :
    j.Carries (fun w => x w ⊓ y w) := by
  intro u w e
  rw [(j.iso e).monic.push_inf, h e, hy e]

theorem Carries.sup (h : j.Carries x) {y} (hy : j.Carries y) :
    j.Carries (fun w => x w ⊔ y w) := by
  intro u w e
  rw [Mor.push_sup, h e, hy e]

end Current

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Radial currents on slots
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}

section
variable {C : Ac} {X Y : C}

theorem _root_.OAI.NumberTheory.Langlands.IsZeroA.onlyFrom (h : IsZeroA X) {f g : Mor X Y} : f = g :=
  (h.eq_from f).trans (h.eq_from g).symm

theorem _root_.OAI.NumberTheory.Langlands.IsZeroA.isoOf (h : IsZeroA X) (k : IsZeroA Y)
    (f : Mor X Y) : f.IsIso := ⟨0,h.onlyFrom,k.onlyFrom⟩

theorem _root_.OAI.NumberTheory.Langlands.IsZeroA.onlyCut [Abel C] (h : IsZeroA X)
    {x y : Sb X} : x = y := by
  rw [← Mor.aid_push x, ← Mor.aid_push y, h]
  simp

end

variable {u v w a b c d : ℝ}

namespace VoidTape

theorem tapeR (h : VoidTape T) (p a b w) :
    IsZeroA (P.reduce p a b (T.T w).obj) :=
  (P.reduce p a b).map_isZero (h.tape w)

theorem slotR (h : VoidTape T) (p a b X w) :
    IsZeroA (P.reduce p a b (T.S X w).obj) :=
  (P.reduce p a b).map_isZero (h.slot X w)

end VoidTape

namespace Fit

variable (H : Fit T)
include H

theorem radS_trans (p X) (h : u ≤ v) (k : v ≤ w) :
    T.radS p X v w ≫ₐ T.radS p X u v = T.radS p X u w := by
  rcases H.cases with s|e
  · exact s.radS_trans p X h k
  · exact (e.slot X w).onlyFrom

theorem radS_comm (p q X) (h : a ≤ b) (k : a ≤ c) (sq : b - a = d - c) :
    T.radS q X b d ≫ₐ T.radS p X a b = T.radS p X c d ≫ₐ T.radS q X a c := by
  rcases H.cases with s|e
  · exact s.radS_comm p q X h k sq
  · exact (e.slot X d).onlyFrom

theorem radG_iso (p X) (h : u ≤ w) : (T.radSG p X u w).IsIso := by
  rcases H.cases with s|e
  · exact s.radSG_iso p X h
  · exact (e.slotG X w).isoOf (e.slotG X u) _

theorem radR_iso {p q} (hq : q ≠ p) (X) (h : u ≤ w) (a b) :
    (T.radSR p q X u w a b).IsIso := by
  rcases H.cases with s|e
  · exact s.radSR_iso hq X h a b
  · exact (e.slotR p a b X w).isoOf (e.slotR p a b X u) _

variable {p q : Nat.Primes} {X Y : Box L}

theorem cross_radS (q) {i} (k : Cross p i X Y a b) (h : u ≤ w) :
    T.cross p X Y w a b ≫ₐ T.radSR p q X u w a b =
      T.radSR p q Y u w a b ≫ₐ T.cross p X Y u a b := by
  rcases H.cases with s|e
  · exact s.cross_radS q k h
  · exact (e.slotR p a b Y w).onlyFrom

/-- Radial current on generic slots. -/
def flow (q : Nat.Primes) (X) : Current fun w => (T.S X w).gen where
  f := T.radSG q X
  iso := H.radG_iso q X
  trans h k := by
    unfold ETape.radSG
    rw [Bundle.map_seq_map, H.radS_trans q X h k]

theorem flow_comm (p q X) : (H.flow p X).Commutes (H.flow q X) := by
  intro _ _ _ _ h k sq
  simp only [flow, ETape.radSG]
  rw [Bundle.map_seq_map, Bundle.map_seq_map, H.radS_comm p q X h k sq]

theorem res (q) (k : Y ≤ X) :
    (H.flow q Y).Natural (H.flow q X) (T.resG X Y) := by
  intro u w h
  rcases H.cases with s|e
  · exact s.res_radSG q k h
  · exact (e.slotG Y w).onlyFrom

/-- Radial current on a local window. -/
def away (hq : q ≠ p) (X a b) :
    Current fun w => P.reduce p a b (T.S X w).obj where
  f u w := T.radSR p q X u w a b
  iso h := H.radR_iso hq X h a b
  trans h k := by
    unfold ETape.radSR
    rw [← AF.map_seq, H.radS_trans q X h k]

theorem resR (hq : q ≠ p) (k : Y ≤ X) (a b) :
    (H.away hq Y a b).Natural (H.away hq X a b) (fun w => T.resR p X Y w a b) := by
  intro u w h
  rcases H.cases with s|e
  · exact s.res_radSR p q k h a b
  · exact (e.slotR p a b Y w).onlyFrom

theorem crossR (hq : q ≠ p) {i} (k : Cross p i X Y a b) :
    (H.away hq Y a b).Natural (H.away hq X a b) (fun w => T.cross p X Y w a b) :=
  fun h => H.cross_radS q k h

theorem slide (hq : q ≠ p) (X a b c d) :
    (H.away hq X a b).Natural (H.away hq X c d)
      (fun w => (P.place p).slide a b c d (T.S X w).obj) := by
  intro u w _
  exact ((P.place p).slide_nat a b c d (T.radS q X u w)).symm

open Ranked

variable {x : ∀ w, (T.S X w).Cut}

theorem flow_rk (h : (H.flow q X).Carries x) (u w) :
    rk (x u) = rk (x w) := by
  suffices e : ∀ {u w}, u ≤ w → rk (x u) = rk (x w) from
    (le_total u w).elim (fun e' => e e') (fun e' => (e e').symm)
  intro a b hab
  rw [← h hab]
  exact (len R.G).sb_push_monic ((H.flow q X).iso hab).monic _

theorem sp_le (h : (H.flow q X).Carries x) (p a b) (e : u ≤ w) :
    (T.radSR p q X u w a b).push (P.sp p a b _ (x w)) ≤ P.sp p a b _ (x u) := by
  have := H.places.spec (Set.mem_univ p)
  exact (P.spec p).push_sp_le _ _ _ _ _ (h e).le

theorem away_sp (hq : q ≠ p) (h : (H.flow q X).Carries x) (a b) :
    (H.away hq X a b).Carries (fun w => P.sp p a b _ (x w)) := by
  have := H.places.spec (Set.mem_univ p)
  intro u w e
  refine eq_of_le_of_rk_ge (H.sp_le h _ _ _ e) (le_of_eq ?_)
  have f := (H.radR_iso hq X e a b).monic
  refine Eq.trans ?_ (R.deg_push_of_monic f _).symm
  change rk _ = rk (P.sp p a b _ (x w))
  unfold PrimePlaces.sp
  rw [Specialization.rk_sp, Specialization.rk_sp, H.flow_rk h u w]

end Fit

end OAI.NumberTheory.Langlands.GaloisReciprocity
