module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Royal
public import OAI.NumberTheory.Langlands.LatticeModifications.FilmAPI

/-! # Gold in windows -/

@[expose] public section

noncomputable section
open Filter Topology
open OAI.NumberTheory.Langlands.LatticeModifications.Pane
open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

variable {C : Ac} [Abel C] [Tau C] [Measured C]
  {B : FB C} {X : C}
  {S A : Type*} [GeneralizedBooleanAlgebra A]

section additivity
omit [Tau C]

lemma add_image_gap {V : C} (Y : Sb V) (G : Sb X) (m n : Mor V X) :
    gap ((m+n).push Y) G ≤ gap (m.push Y) G + gap (n.push Y) G := by
  rw [Mor.gap_push_eq_rk, Mor.gap_push_eq_rk, Mor.gap_push_eq_rk, Mor.add_seq, Mor.seq_add]
  exact Length.rk_add_le ..

lemma add_image_le {V : C} {Y : Sb V} {G : Sb X} {m n : Mor V X}
    (hm : m.push Y ≤ G) (hn : n.push Y ≤ G) : (m+n).push Y ≤ G := by
  have h := add_image_gap Y G m n
  rw [gap_eq_zero.mpr hm, gap_eq_zero.mpr hn, add_zero] at h
  exact gap_eq_zero.mp (le_antisymm h (gap_nonneg ..))

lemma sub_image_le {V : C} {Y : Sb V} {G : Sb X} {m n : Mor V X}
    (hm : m.push Y ≤ G) (hn : n.push Y ≤ G) : (m-n).push Y ≤ G := by
  rw [sub_eq_add_neg]
  apply add_image_le hm
  rw [← gap_eq_zero, Mor.gap_push_eq_rk, Mor.neg_seq, Mor.seq_neg, Length.rk_neg,
    ← Mor.gap_push_eq_rk, gap_eq_zero]
  exact hn

lemma sum_image_gap {V : C} (Y : Sb V) (G : Sb X) {ι : Type*} (s : Finset ι)
    (m : ι → Mor V X) :
    gap ((∑ i ∈ s, m i).push Y) G ≤ ∑ i ∈ s, gap ((m i).push Y) G := by
  classical
  induction s using Finset.induction with
  | empty => simp [gap_eq_zero.mpr (bot_le (a := G))]
  | @insert _ _ hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (add_image_gap ..).trans (add_le_add le_rfl ih)

lemma le_image_of_tiny {V : C} (Y : Sb V) (G : Sb X) {β : A → Mor V X}
    (add : Mask.Add β) {μ : A → ℝ} (ma : Mask.Add μ) (Ω : A)
    (tiny : ∀ ε > 0, ∀ᶠ c in Mask.tiny, c ≤ Ω → gap ((β c).push Y) G ≤ μ c * ε) :
    (β Ω).push Y ≤ G := by
  rw [← gap_eq_zero]
  apply le_antisymm _ (gap_nonneg ..)
  have lim : Tendsto (fun ε ↦ μ Ω * ε) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    by simpa using (tendsto_const_nhds (x := μ Ω)).mul
          (show Tendsto (fun ε ↦ ε) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  apply ge_of_tendsto lim
  filter_upwards [eventually_mem_nhdsWithin] with ε he
  obtain ⟨p,b⟩ := ((Mask.eventually_bits Ω).mp ((tiny ε he).filter_mono (Mask.bits_le Ω))).exists
  rw [← add.sum_parts p, ← ma.sum_parts p, Finset.sum_mul]
  exact (sum_image_gap ..).trans (Finset.sum_le_sum fun c hc ↦ b c hc (p.le hc))

end additivity

lemma cut_gap_gc (p : Sash B) {P : BL B} (hp : P ≤ p.top) (T : Sb p.obj) :
    gap (p.cut P) T = gap P (p.lift T) := by
  rw [← p.gap_lift, gap_eq, gap_eq]
  congr 2
  rw [← p.lift_sup]
  calc
    _ = p.lift (p.cut (P ⊔ p.lift T)) := by rw [p.cut_sup hp (p.high T), p.cut_lift]
    _ = _ := p.lift_cut ((p.low T).trans le_sup_right) (sup_le hp (p.high T))

/-- Contribution of P to an object. -/
def splash {M : BL B} {w : ℝ} (β : Mor (win w M.model) X) (P : BL B) : Sb X :=
  β.push ((Sash.window M w).cut P)

def basin {M : BL B} {w : ℝ} (β : Mor (win w M.model) X) (G : Sb X) : BL B :=
  (Sash.window M w).lift (β.pull G)

variable {M P : BL B} {w : ℝ}

lemma splash_gap (β : Mor (win w M.model) X) (hp : P ≤ M) (G : Sb X) :
    gap (splash β P) G = gap P (basin β G) := by
  erw [splash, Mor.gap_gc]
  exact cut_gap_gc _ hp _

lemma splash_le_iff {β : Mor (win w M.model) X} (hp : P ≤ M) {G : Sb X} :
    splash β P ≤ G ↔ P ≤ basin β G := by
  rw [← gap_eq_zero, splash_gap β hp, gap_eq_zero]

omit [Measured C]

lemma splash_M (β : Mor (win w M.model) X) : splash β M = β.range := by
  let s := Sash.window M w
  have cut : s.cut M = ⊤ := by
    change s.cut s.top = ⊤
    simpa using s.cut_lift ⊤
  exact (congrArg β.push cut).trans β.push_top

lemma splash_le_range (β : Mor (win w M.model) X) : splash β P ≤ β.range := by
  rw [← Mor.push_top]
  exact β.push_mono le_top

end OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty
