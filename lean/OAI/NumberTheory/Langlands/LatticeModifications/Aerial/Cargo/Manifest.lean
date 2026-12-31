module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.BundlePay
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Both
import OAI.Combinatorics.Langlands.GapSup

/-!
# Manifest comparisons

Comparing two sales (jointly across all rows) via raw gap estimates,
tolerating errors proportional to load.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Aerial
open Rates Filter Topology

universe u
variable {I : Type u} {U : UFrame I} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*} {ι : Type*}

/-- Several capsules on the same aerial (e.g. differing scores). -/
structure Cargo (sites : I → Type*) (ι : Type*) (X : Aerial C) where
  cut (i : I) : ι → sites i → Sb (gen (C i) (X.bundle i))
  mass : ι → I → ℝ
  pos (j i) : 0 < mass j i

namespace Cargo

open Combinatorics.Langlands

variable {X Y : Aerial C} (x : Cargo sites ι X) (y : Cargo sites ι Y)

abbrev cap (j : ι) : Capsule C sites where
  bundle := X.bundle
  cut i := x.cut i j
  mass := x.mass j
  unit := X.unit
  mass_pos := x.pos j
  unit_pos := X.unit_pos

abbrev Ready (U : UFrame I) := ∀ j, (x.cap j).Valid U

variable [Fintype ι]

def load (i) (l : ι → Finset (sites i)) :=
  tonnage l (x.cut i)

abbrev OK (U : UFrame I) (S : ι → Set (Σ i, sites i)) (l : ∀ i, ι → Finset (sites i)) :=
  ∀ j, (x.cap j).ListOK U (S j) (fun i => l i j)

variable {x y}

lemma load_bounded (hr : x.Ready U) {S l} (ok : x.OK U S l) :
    ∃ k, ∀ᶠ i in U.f, x.load i (l i) ≤ X.unit i * k := by
  choose c hc using fun j => (hr j).cut_le
  choose d hd using fun j => (ok j).card
  refine ⟨∑ j, 2 * max (c j) 0 * d j, ?_⟩
  filter_upwards [eventually_all.mpr hc, eventually_all.mpr hd] with i hc hd
  rw [load,tonnage,Fintype.sum_sigma,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    _ ≤ ∑ _ : (l i j : Type _), 2 * (max (c j) 0 * x.mass j i) := by
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        ((hc j a).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (x.pos j i).le)) (by norm_num)
    _ = 2 * max (c j) 0 * ((l i j).card * x.mass j i) := by
      simp; ring
    _ ≤ 2 * max (c j) 0 * (d j * X.unit i) :=
      mul_le_mul_of_nonneg_left (hd j) (mul_nonneg (by norm_num) (le_max_right ..))
    _ = _ := by ring

variable (x)

abbrev raw (v : Viewport U) (h : ι → ℝ) (s : Finset ι) (i : I) (l : ι → Finset (sites i)) :=
  manifest (v.W i) l (x.cut i) (v.width i) h s


variable (y)

/-- Raw comparison for lists in the given sets. -/
def Test (v : Viewport U) (S : ι → Set (Σ i, sites i)) (h g : ι → ℝ) : Prop :=
  ∃ m : I → ℝ, (∀ i, 0 < m i) ∧
    Tendsto (fun i => m i * X.unit i / Y.unit i) U.f (𝓝 1) ∧
    ∀ ε > (0:ℝ), ∀ᶠ i in U.f, ∀ l : ι → Finset (sites i),
      (∀ j, ∀ P ∈ l j, ⟨i,P⟩ ∈ S j) → ∀ s t : Finset ι,
      m i * gap (x.raw v h s i l) (x.raw v h t i l) ≤
        gap (y.raw v g s i l) (y.raw v g t i l) + m i * v.width i * ε * x.load i l

variable [Serre.Available.{u}] {v : Viewport U}

abbrev Sale (hr : x.Ready U) (v : Viewport U) (S : ι → Set (Σ i, sites i))
    (h : ι → ℝ) (a : ι → X.Pic v) :=
  ∀ j, (x.cap j).Sold (hr j) v (S j) (h j) (a j)

abbrev Quotes (v : Viewport U) (S : ι → Set (Σ i, sites i))
    (h : ι → ℝ) (a : ι → X.Pic v) (l : ∀ i, ι → Finset (sites i)) :=
  ∀ j, (x.cap j).Quote v (S j) (h j) (a j) (fun i => l i j)


variable {x y} {S : ι → Set (Σ i, sites i)}
  {h g : ι → ℝ} {a : ι → X.Pic v} {b : ι → Y.Pic v}
  {l : ∀ i, ι → Finset (sites i)}

omit [Fintype ι] in
lemma shows (q : x.Quotes v S h a l) (s : Finset ι) :
    (X.sound v).Shows (fun i => x.raw v h s i (l i)) (s.sup a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Sound.shows_bot _
  | @insert j t _ ih =>
    rw [Finset.sup_insert]
    refine ((q j).shows.sup ih).congr (.of_forall fun i => ?_)
    simp only [raw, manifest, Pi.sup_apply, Finset.sup_insert]
    rfl

omit [Fintype ι] in
lemma shows_gap (q : x.Quotes v S h a l) (s t : Finset ι) :
    Tendsto (fun i => gap (x.raw v h s i (l i)) (x.raw v h t i (l i)) / (v.width i * X.unit i))
      U.f (𝓝 (gap (s.sup a) (t.sup a))) :=
  (shows q s).gap (shows q t)

omit [GenericKit] [Serre.Available] in
lemma via_small {a b : ℝ} (k : ℝ) (h : ∀ ε > (0:ℝ), a ≤ b + ε * k) : a ≤ b := by
  have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  simpa using ge_of_tendsto ((t.mul_const k).const_add b) (eventually_mem_nhdsWithin.mono h)

lemma Test.quotes (test : x.Test y v S h g) (hr : x.Ready U)
    (ha : x.Quotes v S h a l) (hb : y.Quotes v S g b l) (s t : Finset ι) :
    gap (s.sup a) (t.sup a) ≤ gap (s.sup b) (t.sup b) := by
  obtain ⟨k,hk⟩ := load_bounded hr (fun j => (ha j).toListOK)
  obtain ⟨m,hm,hlim,tst⟩ := test
  apply via_small k
  intro ε he
  rw [← one_mul (gap (s.sup a) _), ← one_mul (ε*k)]
  refine le_of_tendsto_of_tendsto
    (hlim.mul (shows_gap ha s t))
    ((shows_gap hb s t).add (hlim.mul_const (ε*k))) ?_
  filter_upwards [hk, tst ε he, eventually_all.mpr (fun j => (ha j).sub)] with i hi hz hp
  have hn := (hz (l i) hp s t).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi
      (mul_pos (mul_pos (hm i) (v.width_pos i)) he).le))
  replace hn := div_le_div_of_nonneg_right hn (mul_pos (v.width_pos i) (Y.unit_pos i)).le
  have hx := X.unit_pos i
  have hy := Y.unit_pos i
  have hw := v.width_pos i
  refine le_trans ?_ (hn.trans ?_) <;> apply le_of_eq <;> field_simp


lemma Test.compare [U.CI] (test : x.Test y v S h g)
    (ok : ∀ j l, (x.cap j).ListOK U (S j) l ↔ (y.cap j).ListOK U (S j) l)
    {hr : x.Ready U} {hr' : y.Ready U}
    (ha : x.Sale hr v S h a) (hb : y.Sale hr' v S g b) (s t : Finset ι) :
    gap (s.sup a) (t.sup a) ≤ gap (s.sup b) (t.sup b) := by
  apply via_small (s.card + (t.card:ℝ))
  intro ε he
  choose l a' b' ha' ha_le ha_gap hb' hb_le hb_gap using
    fun j => Capsule.sold_both (ok j) (ha j) (hb j) he
  change ι → X.Pic v at a'
  change ι → Y.Pic v at b'
  have cmp := test.quotes hr (l := fun i j => l j i) ha' hb' s t
  have left : gap (s.sup a) (s.sup a') ≤ (s.card:ℝ) * ε :=
    (gap_sup ..).trans (Finset.sum_le_card_nsmul _ _ _ (fun j _ => (ha_gap j).le) |>.trans_eq
      (nsmul_eq_mul ..))

  have right : gap (t.sup b) (t.sup b') ≤ (t.card:ℝ) * ε :=
    (gap_sup ..).trans (Finset.sum_le_card_nsmul _ _ _ (fun j _ => (hb_gap j).le) |>.trans_eq
      (nsmul_eq_mul ..))
  calc
    _ ≤ (s.card:ℝ) * ε + gap (s.sup a') (t.sup a') :=
      (gap_triangle ..).trans (add_le_add left
        (gap_anti_right (Finset.sup_mono_fun fun j _ => ha_le j) _))
    _ ≤ (s.card:ℝ) * ε + gap (s.sup b) (t.sup b') :=
      add_le_add le_rfl (cmp.trans (gap_mono_left (Finset.sup_mono_fun fun j _ => hb_le j) _))
    _ ≤ _ := by linarith only [right,gap_triangle (s.sup b) (t.sup b) (t.sup b')]

end Cargo
end OAI.NumberTheory.Langlands.LatticeModifications.Aerial
