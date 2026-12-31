module

public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.Price.MapBounded
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceSector
import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Pointwise cuts with sum charge

The basic input for weighted vertex pricing, and for relation between
two prices via a category of triples.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits

variable {ι : Type} [Fintype ι] {C : TriCat.{0}} {D : ι → TriCat.{0}}

structure SumPrice (P : Price C) (Q : ∀ i, Price (D i)) (F : ∀ i, C ⥤ D i) : Prop where
  exact (i) : TriCat.Exact (F i)
  high ⦃p X⦄ : P.High p X ↔ ∀ i, (Q i).High p ((F i).obj X)
  low ⦃p X⦄ : P.Low p X ↔ ∀ i, (Q i).Low p ((F i).obj X)
  charge (X) : P.Z X = ∑ i, (Q i).Z ((F i).obj X)

/-- Construct pointwise price from cut decomposition and orthogonality. -/
theorem exists_sumPrice (Q : ∀ i, Price (D i)) (F : ∀ i, C ⥤ D i)
    (ex : ∀ i, TriCat.Exact (F i))
    (orth : ∀ ⦃p X Y⦄, (∀ i, (Q i).High p ((F i).obj X)) →
      (∀ i, (Q i).Low p ((F i).obj Y)) → ∀ f : X ⟶ Y, f = 0)
    (cut : ∀ p X, ∃ A B, (∀ i, (Q i).High p ((F i).obj A)) ∧
      (∀ i, (Q i).Low p ((F i).obj B)) ∧ C.ext A X B) :
    ∃ P, SumPrice P Q F := by
  let S : Cuts C := {
    High := fun p X => ∀ i, (Q i).High p ((F i).obj X)
    Low := fun p X => ∀ i, (Q i).Low p ((F i).obj X)
    high_iso h e i := (Q i).high_iso (h i) ((F i).mapIso e)
    low_iso h e i := (Q i).low_iso (h i) ((F i).mapIso e)
    high_susp u := forall_congr' fun i => (Q i).high_susp (u.map (ex i))
    low_susp u := forall_congr' fun i => (Q i).low_susp (u.map (ex i))
    orth h l := orth h l
    high_mono h le i := (Q i).high_mono (h i) le
    low_mono h le i := (Q i).low_mono (h i) le
    exists_cut := cut
    bounded X := by
      choose a b h l using fun i => (Q i).bounded ((F i).obj X)
      obtain ⟨x,m⟩ := (Set.finite_range a).bddBelow
      obtain ⟨y,n⟩ := (Set.finite_range b).bddAbove
      exact ⟨x,y,fun i => (Q i).high_mono (h i) (m ⟨i,rfl⟩),
        fun i => (Q i).low_mono (l i) (n ⟨i,rfl⟩)⟩
  }
  let Z (X) := ∑ i, (Q i).Z ((F i).obj X)
  have add : IsCharge Z := by
    intro A X B t
    dsimp [Z]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Q i).add (t.map (ex i))
  refine ⟨S.toPrice Z add ?_, ex, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl⟩
  refine S.hasAngles_of_local add (δ := 1/2) (by norm_num) ?_
  rintro x y X xy w ⟨h,l⟩ n
  have im p : turnIm p (Z X) = ∑ i, turnIm p ((Q i).Z ((F i).obj X)) :=
    map_sum (turnImCLM p) _ _
  have a : 0 < turnIm x (Z X) := by
    rw [im]
    refine Finset.sum_pos' (fun i _ => (Q i).turnIm_nonneg
      ⟨h i, (Q i).low_mono (l i) (by linarith)⟩) ?_
    obtain ⟨i,ni⟩ : ∃ i, ¬ IsZero ((F i).obj X) := by
      by_contra! z
      exact n (S.isZero h (fun i => (Q i).low_zero _ (z i)))
    exact ⟨i,Finset.mem_univ _, (Q i).turnIm_pos (b := y) (by linarith) ⟨h i,l i⟩ ni⟩
  have b : turnIm y (Z X) ≤ 0 := by
    rw [im]
    exact Finset.sum_nonpos fun i _ => (Q i).turnIm_nonpos
      ⟨(Q i).high_mono (h i) (by linarith), l i⟩
  obtain ⟨p,hp,r⟩ := exists_onRay_of_turnIm_pos_nonpos xy a b
  exact ⟨p,hp,a.trans_le ((le_abs_self _).trans (abs_turnIm_le ..)),r⟩

namespace SumPrice

variable {P : Price C} {Q : ∀ i, Price (D i)} {F : ∀ i, C ⥤ D i} (s : P.SumPrice Q F)

include s

lemma strict (i) : P.Strict (Q i) (F i) 0 where
  high := fun _ _ h => by simpa using s.high.mp h i
  low := fun _ _ h => by simpa using s.low.mp h i

lemma map_cut (i) {p} {A X B} (t : P.IsCut p A X B) :
    (Q i).IsCut p ((F i).obj A) ((F i).obj X) ((F i).obj B) :=
  ⟨s.high.mp t.high i,s.low.mp t.low i,t.ext.map (s.exact i)⟩

lemma mass (X) : P.mass X = ∑ i, (Q i).mass ((F i).obj X) := by
  symm
  apply P.eq_mass (m := fun X => ∑ i, (Q i).mass ((F i).obj X))
  · intro p A Y B t
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Q i).mass_split (s.map_cut i t)
  · intro p d Y hd w h
    rw [s.charge]
    constructor
    · refine le_trans ?_ ((le_abs_self _).trans (abs_turnRe_le p _))
      rw [← turnReCLM_apply, map_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (Q i).cos_mul_mass_le_narrow hd w
        ⟨s.high.mp h.1 i, s.low.mp h.2 i⟩
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (Q i).norm_Z_le_mass _)

lemma cost {X Y} (f : X ⟶ Y) :
    P.cost f = ∑ i, (Q i).cost ((F i).map f) := by
  unfold Price.cost
  rw [s.mass]
  exact Finset.sum_congr rfl fun i _ => ((Q i).cost_map (s.exact i) f).symm

lemma mass_le (i X) : (Q i).mass ((F i).obj X) ≤ P.mass X := by
  rw [s.mass]
  exact Finset.single_le_sum (f := fun j => (Q j).mass ((F j).obj X))
    (fun j _ => (Q j).mass_nonneg _) (Finset.mem_univ i)

lemma mapBounded (i) : P.MapBounded (Q i) (F i) :=
  ⟨⟨_,(s.strict i).sends⟩,1,by simpa using s.mass_le i⟩

lemma tendsto_cost {J : Type*} {l : Filter J} {X Y : J → C} {f : ∀ j, X j ⟶ Y j}
    (t : ∀ i, Filter.Tendsto (fun j => (Q i).cost ((F i).map (f j))) l (nhds 0)) :
    Filter.Tendsto (fun j => P.cost (f j)) l (nhds 0) := by
  simp_rw [s.cost]
  simpa using tendsto_finsetSum Finset.univ fun i _ => t i

end SumPrice

end OAI.NumberTheory.Langlands.Price
