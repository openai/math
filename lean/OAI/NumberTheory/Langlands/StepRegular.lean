module

public import OAI.NumberTheory.Langlands.StepFunctions
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Step functions — one-sided regularity and subdivision
-/

public section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands


namespace SameCell

variable {c : Set ℝ} {x y z : ℝ}

lemma refl (c : Set ℝ) (x : ℝ) : SameCell c x x := fun _ _ ↦ Iff.rfl

lemma symm (h : SameCell c x y) : SameCell c y x := fun t ht ↦ (h t ht).symm

lemma trans (h : SameCell c x y) (h' : SameCell c y z) : SameCell c x z :=
  fun t ht ↦ (h t ht).trans (h' t ht)

lemma left (hc : c.Finite) (x : ℝ) :
    ∃ a < x, ∀ y ∈ Ioc a x, SameCell c y x := by
  induction c, hc using Set.Finite.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := exists_lt x
    exact ⟨a, ha, fun _ _ _ ht ↦ ht.elim⟩
  | @insert t c _ _ ih =>
    obtain ⟨a, ha, h⟩ := ih
    rcases le_or_gt x t with hx | hx
    · refine ⟨a, ha, fun y hy r hr ↦ ?_⟩
      rcases hr with rfl | hr
      · exact iff_of_true (hy.2.trans hx) hx
      · exact h y hy r hr
    · refine ⟨max t a, max_lt hx ha, fun y hy r hr ↦ ?_⟩
      obtain ⟨hy₁, hy₂⟩ := max_lt_iff.mp hy.1
      rcases hr with rfl | hr
      · exact iff_of_false hy₁.not_ge hx.not_ge
      · exact h y ⟨hy₂, hy.2⟩ r hr

lemma right (hc : c.Finite) (x : ℝ) :
    ∃ b > x, ∀ y ∈ Ioc x b, ∀ z ∈ Ioc x b, SameCell c y z := by
  induction c, hc using Set.Finite.induction_on with
  | empty =>
    obtain ⟨b, hb⟩ := exists_gt x
    exact ⟨b, hb, fun _ _ _ _ _ ht ↦ ht.elim⟩
  | @insert t c _ _ ih =>
    obtain ⟨b, hb, h⟩ := ih
    rcases le_or_gt t x with hx | hx
    · refine ⟨b, hb, fun y hy z hz r hr ↦ ?_⟩
      rcases hr with rfl | hr
      · exact iff_of_false (hx.trans_lt hy.1).not_ge (hx.trans_lt hz.1).not_ge
      · exact h y hy z hz r hr
    · refine ⟨min t b, lt_min hx hb, fun y hy z hz r hr ↦ ?_⟩
      obtain ⟨hy₁, hy₂⟩ := le_min_iff.mp hy.2
      obtain ⟨hz₁, hz₂⟩ := le_min_iff.mp hz.2
      rcases hr with rfl | hr
      · exact iff_of_true hy₁ hz₁
      · exact h y ⟨hy.1, hy₂⟩ z ⟨hz.1, hz₂⟩ r hr

end SameCell

namespace StepOn

variable {α : Type*} {s : Set ℝ} {f : ℝ → α}

lemma left_const (hf : StepOn f s) {x : ℝ} (hx : x ∈ s) :
    ∃ a < x, ∀ y ∈ Ioc a x ∩ s, f y = f x := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨a, ha, e⟩ := SameCell.left hc x
  exact ⟨a, ha, fun y hy ↦ h hy.2 hx (e y hy.1)⟩

lemma right_const (hf : StepOn f s) (x : ℝ) :
    ∃ b > x, ∀ y ∈ Ioc x b ∩ s, ∀ z ∈ Ioc x b ∩ s, f y = f z := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨b, hb, e⟩ := SameCell.right hc x
  exact ⟨b, hb, fun y hy z hz ↦ h hy.2 hz.2 (e y hy.1 z hz.1)⟩

lemma eventually_left (hf : Step f) (x : ℝ) : ∀ᶠ y in 𝓝[≤] x, f y = f x := by
  obtain ⟨a, ha, e⟩ := hf.left_const (mem_univ x)
  filter_upwards [Ioc_mem_nhdsLE ha] with y hy using e y ⟨hy, trivial⟩

lemma comp_add_const {t : Set ℝ} (hf : StepOn f t) (a : ℝ) (h : MapsTo (· + a) s t) :
    StepOn (fun x ↦ f (x + a)) s :=
  hf.comp h (fun b ↦ (mem_Iic (b - a)).congr (fun x _ ↦ by simp [le_sub_iff_add_le]))

lemma comp_pos_mul {t : Set ℝ} (hf : StepOn f t) {a : ℝ} (ha : 0 < a)
    (h : MapsTo (a * ·) s t) : StepOn (fun x ↦ f (a * x)) s :=
  hf.comp h (fun b ↦ (mem_Iic (b / a)).congr (fun x _ ↦ by simp [le_div_iff₀' ha]))

end StepOn

end OAI.NumberTheory.Langlands

/-!
## Subdividing bounded intervals to respect a step function
-/

namespace OAI.NumberTheory.Langlands


namespace StepOn

variable {α : Type*} {a b : ℝ} {f : ℝ → α}

/-- Subdivision principle. To prove an interval property closed under
concatenation, it suffices to prove it on all sufficiently short subintervals
where the step data are constant. -/
lemma chain_small (hf : StepOn f (Ioc a b)) (hab : a < b)
    {P : ℝ → ℝ → Prop} {δ : ℝ} (hδ : 0 < δ)
    (cell : ∀ l r, a ≤ l → l < r → r ≤ b → r - l ≤ δ →
      (∀ x ∈ Ioc l r, f x = f r) → P l r)
    (join : ∀ l m r, a ≤ l → l < m → m < r → r ≤ b → P l m → P m r → P l r) :
    P a b := by
  have stepR (l) (hl : l ∈ Ico a b) : ∃ r ∈ Ioc l b, P l r := by
    obtain ⟨c, hc, e⟩ := hf.right_const l
    let r := min (min b c) (l + δ)
    have hr : l < r := lt_min (lt_min hl.2 hc) (lt_add_of_pos_right _ hδ)
    have rb := (min_le_left _ _).trans (min_le_left b c) (a := r)
    have rc := (min_le_left _ _).trans (min_le_right b c) (a := r)
    refine ⟨r, ⟨hr, rb⟩, cell l r hl.1 hr rb
      (sub_le_iff_le_add'.mpr (min_le_right _ _)) ?_⟩
    exact fun x hx ↦ e x ⟨⟨hx.1, hx.2.trans rc⟩, hl.1.trans_lt hx.1, hx.2.trans rb⟩
      r ⟨⟨hr, rc⟩, hl.1.trans_lt hr, rb⟩
  let S := {r ∈ Ioc a b | P a r}
  have ne : S.Nonempty := stepR a ⟨le_rfl, hab⟩
  have bd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  let x := sSup S
  have hx : x ∈ Ioc a b := by
    obtain ⟨r, hr⟩ := ne
    exact ⟨hr.1.1.trans_le (le_csSup bd hr), csSup_le ⟨r, hr⟩ (fun _ ht ↦ ht.1.2)⟩
  have px : P a x := by
    obtain ⟨c, hc, e⟩ := hf.left_const hx
    obtain ⟨l, hl, hll⟩ := exists_lt_of_lt_csSup ne (max_lt hc (sub_lt_self x hδ))
    rcases (le_csSup bd hl).eq_or_lt with he | hlx
    · exact (show l = x from he) ▸ hl.2
    obtain ⟨hcl, hdl⟩ := max_lt_iff.mp hll
    refine join a l x le_rfl hl.1.1 hlx hx.2 hl.2
      (cell l x hl.1.1.le hlx hx.2 (sub_le_comm.mp hdl.le) ?_)
    exact fun y hy ↦ e y ⟨⟨hcl.trans hy.1, hy.2⟩, hl.1.1.trans hy.1, hy.2.trans hx.2⟩
  rcases hx.2.eq_or_lt with he | hxb
  · rwa [← he]
  obtain ⟨r, hr, pr⟩ := stepR x ⟨hx.1.le, hxb⟩
  have h : r ∈ S :=
    ⟨⟨hx.1.trans hr.1, hr.2⟩, join a x r le_rfl hx.1 hr.1 hr.2 px pr⟩
  exact (hr.1.not_ge (le_csSup bd h)).elim

lemma chain (hf : StepOn f (Ioc a b)) (hab : a < b)
    {P : ℝ → ℝ → Prop}
    (cell : ∀ l r, a ≤ l → l < r → r ≤ b →
      (∀ x ∈ Ioc l r, f x = f r) → P l r)
    (join : ∀ l m r, a ≤ l → l < m → m < r → r ≤ b → P l m → P m r → P l r) :
    P a b :=
  hf.chain_small hab zero_lt_one (fun l r hl h hr _ ↦ cell l r hl h hr) join

lemma join {c : ℝ} (h : StepOn f (Ioc a b)) (h' : StepOn f (Ioc b c)) :
    StepOn f (Ioc a c) :=
  (mem_Iic b).split (h.mono (fun _ hx ↦ ⟨hx.1.1, hx.2⟩))
    (h'.mono (fun _ hx ↦ ⟨lt_of_not_ge hx.2, hx.1.2⟩))

lemma glue {c : ℝ} {g : ℝ → α} (h : StepOn f (Ioc a b)) (h' : StepOn g (Ioc b c)) :
    StepOn (fun x ↦ if x ≤ b then f x else g x) (Ioc a c) :=
  (h.congr (fun _ hx ↦ (ite_eq_left hx.2).symm)).join
    (h'.congr (fun _ hx ↦ (ite_eq_right hx.1.not_ge).symm))

end StepOn

end OAI.NumberTheory.Langlands
