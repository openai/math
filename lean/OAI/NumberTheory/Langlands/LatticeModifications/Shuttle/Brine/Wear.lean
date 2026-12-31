module

public import OAI.NumberTheory.Langlands.Cuts.Trunc
public import OAI.NumberTheory.Langlands.PriceCost
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Leg.Boot
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Upper cut stability, uniform via destination test

Given a transformation between two exact functors preserving
prices' strict cuts, wear (cone-cost) of that transformation at
the upper cut of Y is small when wear at Y is small. Uniformity
over all transformations with given mass bound on the destination
functor. The cut-error estimate from the pricing lemma uses right
continuity of Y here.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine

open CategoryTheory Filter Topology

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}
  {F : C ⥤ D} {X Y : C} {f : X ⟶ Y} {p : ℝ}

structure Rack (P : Price C) (Q : Price D) (F : C ⥤ D) : Prop where
  exact : TriCat.Exact F
  strict : P.Strict Q F 0

namespace Rack

lemma high (h : Rack P Q F) (x : P.High p X) : Q.High p (F.obj X) := by
  simpa using h.strict.high x

lemma low (h : Rack P Q F) (x : P.Low p X) : Q.Low p (F.obj X) := by
  simpa using h.strict.low x

lemma leg (h : Rack P Q F) (l : Leg P.toCuts p f) :
    Leg Q.toCuts p (F.map f) :=
  l.map h.exact (fun _ => h.high) (fun _ => h.low)

lemma isCut (h : Rack P Q F) {A B} (x : P.IsCut p A X B) :
    Q.IsCut p (F.obj A) (F.obj X) (F.obj B) :=
  ⟨h.high x.high, h.low x.low, x.ext.map h.exact⟩

lemma strip (h : Rack P Q F) (a b : ℝ) (X : C) :
    Q.mass (Q.piece a b (F.obj X)) = Q.mass (F.obj (P.piece a b X)) :=
  Q.mass_iso <|
    (Q.lower_iso b (h.isCut (P.cut a X)).upper.some).some ≪≫
      (h.isCut (P.cut b _)).lower.some

end Rack

private lemma cmp (l : Leg P.toCuts p f) :
    IsIso (P.liftInc p l.high f) :=
  l.unique (.of_tri (P.cut_tri p Y) (P.upper_high ..) (P.lower_low ..)) _
    (P.liftInc_inc ..)

lemma ladder {A B : C} {a : A ⟶ B} (r : X ⟶ A) (s : Y ⟶ B)
    (l : Leg P.toCuts p f) (l' : Leg P.toCuts p a) (sq : r ≫ a = f ≫ s) :
    P.cost r = P.cost (P.upperMap p s) := by
  have := cmp l
  have := cmp l'
  have e : r ≫ P.liftInc p l'.high a = P.liftInc p l.high f ≫ P.upperMap p s := by
    apply P.inc_ext p l.high
    rw [Category.assoc, P.liftInc_inc, sq, Category.assoc, P.upperMap_inc, P.liftInc_inc_assoc]
  rw [← P.cost_comp_iso r (P.liftInc p l'.high a), e, P.cost_iso_comp]

-- Short seam: this estimate is provided by ../../../CutError, wiring after view.
class LossAPI : Prop where
  loss {δ : ℝ} : 0 < δ → ∃ k : ℝ, 0 < k ∧
    ∀ {C : TriCat.{0}} (P : Price C) {X Y} (f : X ⟶ Y) (p : ℝ),
      P.cost (P.upperMap p f) ≤ k * P.cost f + P.mass (P.piece p (p+δ) Y)

lemma wear [LossAPI] (reg : P.Regular) (l : Leg P.toCuts p f)
    (Q : Price D) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {F G : C ⥤ D}, Rack P Q F → Rack P Q G →
        (∀ Z, Q.mass (G.obj Z) ≤ K * P.mass Z) →
        ∀ (u : F.obj X ⟶ G.obj X) (v : F.obj Y ⟶ G.obj Y),
          u ≫ G.map f = F.map f ≫ v → Q.cost v ≤ δ → Q.cost u ≤ ε := by
  have tail : Tendsto (fun q => K * (P.mass (P.lower q Y) - P.mass (P.lower p Y)))
      (𝓝[>] p) (𝓝 0) := by
    simpa using ((((reg Y p).mono Set.Ioi_subset_Ici_self).tendsto.sub_const
      (P.mass (P.lower p Y))).const_mul K)
  obtain ⟨q,r,small⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi p))
      (tail.eventually (gt_mem_nhds (half_pos he)))).exists
  change p < q at r
  obtain ⟨k,hk,h⟩ := LossAPI.loss (sub_pos.mpr r)
  refine ⟨ε / 2 / k, by positivity, ?_⟩
  intro F G s t kG u v sq hv
  rw [ladder u v (s.leg l) (t.leg l) sq]
  refine (h Q v p).trans ?_
  rw [add_sub_cancel, t.strip]
  rw [← add_halves ε]
  refine add_le_add ((le_div_iff₀' hk).mp hv) ((kG _).trans ?_)
  rw [P.mass_piece r.le]
  exact small.le

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine
