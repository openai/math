module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Garnish
import OAI.NumberTheory.Langlands.LatticeModifications.Salad
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-! Morsels: subobjects of a meal assembled from annual sides. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
open PIT Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {M : Machine I}
    {a b : Batch M.N}

section
variable (U : UFrame I) (p : Lamps M)

lemma morsel_top (a : Batch M.N) :
    morsel U p (a := a) (fun _ => ⊤) = ⊤ :=
  (plank U p).totalSub_top _

lemma morsel_bot (a : Batch M.N) :
    morsel U p (a := a) (fun _ => ⊥) = ⊥ :=
  (plank U p).totalSub_bot _

lemma morsel_inf (X Y : Sides p a) :
    morsel U p (fun i => X i ⊓ Y i) = morsel U p X ⊓ morsel U p Y :=
  (plank U p).totalSub_inf _ _ _

lemma morsel_sup (X Y : Sides p a) :
    morsel U p (fun i => X i ⊔ Y i) = morsel U p X ⊔ morsel U p Y :=
  (plank U p).totalSub_sup _ _ _

lemma morsel_sup_finset {ι : Type*} (s : Finset ι) (X : ι → Sides p a) :
    morsel U p (fun i => s.sup fun j => X j i) = s.sup (fun j => morsel U p (X j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, morsel_bot]
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [← ih]
    exact morsel_sup U p _ _
end

variable {U : UFrame I} {p : Lamps M}

lemma morsel_push (ha : HasRoom U p a) (hb : HasRoom U p b)
    (f : Tape M a b) (X : Sides p a) :
    morsel U p (fun i => (f.map p i).push (X i)) =
      (mealMap U p f).push (morsel U p X) :=
  (plank U p).totalSub_push _ _ ha hb _ _

lemma morsel_pull (ha : HasRoom U p a) (hb : HasRoom U p b)
    (f : Tape M a b) (Y : Sides p b) :
    morsel U p (fun i => (f.map p i).pull (Y i)) =
      (mealMap U p f).pull (morsel U p Y) :=
  (plank U p).totalSub_pull _ _ ha hb _ _

lemma sb_morsel (h : HasRoom U p a) (X : Sides p a) :
    Tendsto (fun i => (len _).sb (X i)) U.f (𝓝 ((len _).sb (morsel U p X))) := by
  unfold morsel
  erw [(plank U p).totalSub_eq _ h, (len _).sb_push_monic
    ((plank U p).totalIso _ h).inv_isIso.monic]
  exact (U.ranked_transfers _).sb ((plank U p).obj _ h) X

lemma defect_morsels (h : HasRoom U p a) (X Y : Sides p a) :
    Tendsto (fun i => len _ ((X i).defect (Y i))) U.f
      (𝓝 (len _ ((morsel U p X).defect (morsel U p Y)))) := by
  simp only [Salad.len_defect]
  rw [← morsel_inf]
  exact (sb_morsel h X).sub (sb_morsel h _)

lemma morsel_le_iff (h : HasRoom U p a) (X Y : Sides p a) :
    morsel U p X ≤ morsel U p Y ↔
      Tendsto (fun i => len _ ((X i).defect (Y i))) U.f (𝓝 0) := by
  constructor
  · intro e
    have t := defect_morsels h X Y
    rwa [Salad.len_defect, inf_eq_left.mpr e, sub_self] at t
  · intro d
    have e := tendsto_nhds_unique (defect_morsels h X Y) d
    rw [Salad.len_defect, sub_eq_zero] at e
    exact inf_eq_left.mp (Measured.faithful.sb_eq inf_le_left e.symm)

lemma morsel_mono {X Y : Sides p a} (e : ∀ᶠ i in U.f, X i ≤ Y i) :
    morsel U p X ≤ morsel U p Y := by
  by_cases h : HasRoom U p a
  · refine (morsel_le_iff h _ _).mpr (tendsto_const_nhds.congr' ?_)
    filter_upwards [e] with i he
    rw [Salad.len_defect, inf_eq_left.mpr he, sub_self]
  · exact ((plank U p).sub_total_subsingleton _ h |>.allEq _ _).le

lemma morsel_congr {X Y : Sides p a} (e : ∀ᶠ i in U.f, X i = Y i) :
    morsel U p X = morsel U p Y :=
  le_antisymm (morsel_mono (e.mono fun _ => Eq.le)) (morsel_mono (e.mono fun _ => Eq.ge))

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
