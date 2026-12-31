module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine
public import OAI.NumberTheory.Langlands.Probe.Assemble
public import OAI.NumberTheory.Langlands.Probe.Travel
import OAI.NumberTheory.Langlands.Probe.Reach
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Temperature control on slices of a joint display

Preservation of high and low phases by the primary (at a fixed width
in the outer axis) and secondary (inner axis) slices.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine

open _root_.CategoryTheory DG Filter Topology Probe

lemma Transmission.preDisplay {C D E : TriCat.{0}}
    {P : Price C} {Q : Price D} {R : Price E}
    {F : C ⥤ D} {G : D ⥤ E} {a b : ℝ}
    (t : Transmission Q R G a b) (h : P.Display Q F) :
    Transmission P R (F ⋙ G) a b where
  ge g := t.ge (h.ge_iff.mpr g)
  low l := t.low (h.low l)
  mass := t.mass.imp fun K hk X => by rw [← h.mass]; exact hk _

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {C : TriCat.{0}} {P : Price C} {A B : DGCat.{0}} [Stable A] [Stable B]
variable [PricingAPI]
    {Q : {q : Price A.triCat // q.Complete}}
    {R : {q : Price B.triCat // q.Complete}}

lemma transmit_eval (d : ι → ℕ) {z} (hz : z ∈ upper) (x : ι → ℚ) :
    Transmission (price d Q z) Q.val (tests ℚ d A x)
      (right d z (real x)) (left d z (real x)) where
  ge := (model d Q).eval_ge hz x
  low := (model d Q).eval_low hz x
  mass := ((model d Q).eval_mass hz x).imp fun _ h => h.2

lemma Transmission.post [ComparisonAPI] {f : Enh A B} {a b : ℝ}
    (t : Transmission Q.val R.val f.h a b)
    (d : ι → ℕ) {z} (hz : z ∈ upper) :
    Transmission (price d Q z) (price d R z) (f.post (shape ℚ d)).h a b := by
  have s := reach_post (model d Q).toView (model d R) f (fun _ _ => t.ge) (fun _ _ => t.low) t.mass hz
  exact ⟨s.ge, s.low, s.mass⟩

@[expose] def Layered (P : Price C) (Q : {q : Price A.triCat // q.Complete})
    (ζ : ι → ℂ) (F : C ⥤ (cat ℚ d (cat ℚ d A)).triCat) : Prop :=
  ∀ α ∈ upper, ∀ β ∈ upper, α + β = ζ →
    P.Display (price d (run d Q β) α) F

variable {ζ : ι → ℂ} {F : C ⥤ (cat ℚ d (cat ℚ d A)).triCat}

lemma layered_cur [ComparisonAPI] {G : C ⥤ (cat ℚ (Sum.elim d d) A).triCat}
    (h : ∀ α ∈ upper, ∀ β ∈ upper, α + β = ζ →
      P.Display (price (Sum.elim d d) Q (Sum.elim α β)) G)
    (c : AxisCurry ℚ d d A) :
    Layered P Q ζ (G ⋙ c.cur.h) := by
  intro α a β b s
  have u : Sum.elim α β ∈ upper := by
    rintro (i|i)
    · exact a _
    · exact b _
  exact (h α a β b s).trans (c.display Q u)

variable (h : Layered P Q ζ F) (hz : ζ ∈ upper)
    (hp : P.Regular) (e : TriCat.Exact F)
include h hz hp e

lemma Layered.vertical (x : ι → ℚ) :
    P.Strict (price d Q (fun i => ζ i + real x i)) (F ⋙ tests ℚ d _ x) 0 := by
  refine strict (d := d) ?_ hz (model d Q).continuousOn hp
    (e.comp (eval_exact ..))
  intro α a β b s
  exact (transmit_eval d a x).preDisplay (h α a β b s)

abbrev focus (d : ι → ℕ) (A : DGCat.{0}) (x : ι → ℚ) :
    Enh (cat ℚ d (cat ℚ d A)) (cat ℚ d A) :=
  (vert A (corner d x)).enh.post (shape ℚ d)

lemma Layered.horizontal [ComparisonAPI] (x : ι → ℚ) :
    P.Strict (price d Q (fun i => ζ i + real x i)) (F ⋙ (focus d A x).h) 0 := by
  refine strict (d := d) ?_ hz (model d Q).continuousOn hp
    (e.comp (focus d A x).exact)
  intro α a β b s
  have o : Transmission (run d Q α).val Q.val (vert A (corner d x)).enh.h
      (right d α (real x)) (left d α (real x)) := by
    rw [Strict.enh_h]
    exact transmit_eval d a x
  exact (o.post d b).preDisplay (h β b α a ((add_comm ..).trans s))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine
