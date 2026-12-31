module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Windlass
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cord
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Staffed.Dove
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
Horizontal journey through static waves at fixed mass.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

class Horizontal : Prop where
  law {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} :
    Aboard s p → HorizontalLaw s M

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
variable [Serre.Available.{0}]

open Sack

omit [Serre.Available] in
private lemma light_load {M : Machine I} (s : Station I) :
    Load s (fun _ => ∅) 0 (Batch.text M (fun _ => ∅)) where
  width := by
    refine ⟨fun _ => 0, Approaches.const (fun _ _ => rfl), .of_forall fun i j => ?_⟩
    change deg (undeg (deg ∅)) = deg ∅ ∧ (undeg (deg ∅)).width = 0
    rw [undeg_deg]; exact ⟨rfl, Tokens.width_empty⟩
  reserve := by
    unfold Batch.text
    rw [Batch.use_word]
    exact .of_forall fun _ => Finset.Subset.refl _
  bound := by
    refine ⟨1, .of_forall fun i => ?_⟩
    unfold Batch.text
    rw [weight_word]; exact (Bench.rank_unit _).le

omit [Serre.Available] in
private lemma lull_neutral {M : Machine I} {s : Station I} {w : Qty} {p : Lamps M} {r a b f}
    (h : Aboard s p) (white : s.F.White w) (l : Lulls s w (fun _ => ∅) r a b f) :
    f.Neutral s p :=
  (Tape.neutral_text_empty s p (fun i => (h.full i).toGood) f).mp
    (l.keeps h (light_load _) (by rwa [add_zero])).1

variable {r : Region (x.machine m)}

lemma Staffed.travel [Horizontal] (s : Staffed x U m X) (bank : BankZone U r)
    {w : Qty} {a : ℝ} {p q y z} (u : Wave x U m X p w y a) (v : Wave x U m X q w z a)
    (A : Batch (x.machine m).N → (I → Qty) → Prop)
    (step : ∀ {p q y z}, Wave x U m X p w y a → Wave x U m X q w z a →
      (∀ᶠ i in U.f, y i ≤ z i) → ∀ f : Tape (x.machine m) p q, f.Uses U r →
      (mealMap U (x.lamp m) f).IsIso → (A p y ↔ A q z)) :
    A p y ↔ A q z := by
  have journey := (Horizontal.law s.aboard).cord_empty s.canon.normal.inked bank u.marked u.mass rfl v.marked v.mass rfl
  let P : Sack (x.machine m) → Prop := Cord (m.station U X) (m.mark X) w a
  suffices ∀ {g h}, Windlass (m.station U X) w a (fun _ => ∅) r P g h → (A g.box g.year ↔ A h.box h.year)
    from this journey
  have wave {g} (pg : P g) : Wave x U m X g.box w g.year a := ⟨pg.marked _, u.white, pg.hasMass⟩
  intro g h walk
  induction walk with
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | step f _ _ pg _ _ ph l =>
     exact step (wave pg) (wave ph) l.fees f l.uses
       (s.vacant (s.fits (wave pg)) (s.fits (wave ph)) (lull_neutral s.aboard u.white l))

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
