module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Seats

import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyTower

/-!
# Wage economy

Equal pay through isotopies by exact revenue.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

section
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C}
variable {Z : Type*} [GeneralizedBooleanAlgebra Z]
variable {K : Z → Sb X} {L : Z → Sb Y} {μ : Z → ℝ}

lemma Revenue.assembles (k : Revenue K μ)
    (climb : Climb (len C) fun _ => True) (z : Z) :
    Assembly z K μ (collect z K).β :=
  collect_spec ((k.captures z).exists_assembly climb (fun _ => trivial))

lemma Revenue.onto (k : Revenue K μ) (l : Revenue L μ)
    (climb : Climb (len C) fun _ => True)
    {f : Mor X Y} (send : ∀ z, f.push (K z) ≤ L z) (epic : f.Epic) (z : Z) :
    f.push (K z) = L z := by
  have u := k.assembles climb z
  have v := l.assembles climb z
  have mono := (len_faithful C).monic_of_rk
    (((len C).rk_epic (u.epic v send epic)).trans (v.attains.trans u.attains.symm))
  have kv := k.ker_eq u z
  have lv := l.ker_eq v z
  rw [inf_idem] at kv lv
  rw [← kv, ← mono.ker_seq, u.comm v send z, Mor.ker_seq, lv, epic.push_pull]

end

namespace Cuisine

open PIT Supply
variable {I : Type} {M : Machine I} [Serre.Available.{0}] {p : Lamps M}
variable {s : Station I} {Z : Type} [GeneralizedBooleanAlgebra Z]

abbrev Loft (U : UFrame I) (p : Lamps M) :=
  Climb (len (bowl U p).C) fun _ => True

namespace Wage

/-- Iso pays at same pose and mass imply match. -/
def Even (s : Station I) (w : Wage s.U p Z) :=
  ∀ {x b a y m c a' y' m'}, w.pose x b → Swell M s x a y m c →
    Swell M s x a' y' m' c → ∀ {f},
    w.Accord x b x b f → f.IsIso → w.Match x b (a := a) (a' := a') x b f

lemma even [s.U.CI] (loft : Loft s.U p) {w : Wage s.U p Z}
    {fee : Qty → Z → ℝ}
    (earn : ∀ {x b a y m c}, w.pose x b → Swell M s x a y m c →
      Revenue (w.recipe.k x a) (fun z => c * fee x z))
    (cut : ∀ {x b a y m c a' y' m'}, w.pose x b → Swell M s x a y m c →
      Swell M s x a' y' m' c → rk (w.cut x b a) = rk (w.cut x b a')) :
    Even s w := by
  intro x b a y m c a' y' m' pose A B f h e
  refine ⟨h.src,h.tgt,e,(earn pose A).onto (earn pose B) loft h.sends e.epic,?_⟩
  by_contra ne
  have lt := rk_strictMono (lt_of_le_of_ne h.carries ne)
  exact lt.ne (((len _).sb_push_monic e.monic _).trans (cut pose A B))

end Wage

namespace Recipe.Good
open scoped Wage

variable [ci : s.U.CI] (loft : Loft s.U p)
variable {r : Recipe s.U p Z} {wide : Qty → Prop} {fee : Qty → Z → ℝ}
variable (h : r.Good s wide fee)
include ci loft h

lemma assembles {x} (hx : wide x) {a y m c} (ha : Swell M s x a y m c) (z : Z) :
    Assembly z (r.k x a) (fun z => c * fee x z) (r.total z x a).β :=
  (h.earns hx ha).assembles loft z

lemma seats (worth : ∃ vol, Worthy s p vol)
    (white : ∀ {x}, wide x → s.F.White x) :
    Wage.Seats s (r.wage wide) where
  worth := worth
  white p := white p.1
  nonneg p := p.2.ge
  below p u v := ⟨p.1, le_antisymm (v.trans p.2.le) u⟩
  full p a := ⟨_,h.assembles loft p.1 a⟩
  sends p a q := h.sends p.1 a q.1
  openCut _ _ := rfl
  anti _ _ _ _ := le_rfl
  moves _ _ _ _ _ := le_top

lemma charges : Wage.Charges s (r.wage wide) (fun x _ => fee x) := by
  intro x b a y m c pose A z
  have u := h.assembles loft pose.1 A z
  rw [Wage.share_eq]
  change rk (spread (r.total z x a).β ⊤) = _
  rw [u.spread_top,Sb.rk_top,u.attains]

lemma even {vol} (worth : Worthy s p vol) :
    Wage.Even s (r.wage wide) := by
  refine Wage.even loft (w := r.wage wide) (fee := fee) (fun p => h.earns p.1) ?_
  intro x b a y m c a' y' m' _ A B
  change rk (⊤ : Sb (meal _ _ _)) = rk (⊤ : Sb (meal _ _ _))
  rw [Sb.rk_top,Sb.rk_top, worth.price A, worth.price B]

end Recipe.Good

end Cuisine
end OAI.NumberTheory.Langlands.LatticeModifications
