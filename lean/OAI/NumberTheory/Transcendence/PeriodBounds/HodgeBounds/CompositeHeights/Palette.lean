module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Env
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Binomial
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget
import OAI.NumberTheory.Transcendence.LocalEstimates.EmbeddingRates.Rates

/-!
# Palettes: the admissible scalar slope costs

 Additive criterion, uniform in the stages. The other
vertices are a parameter; construct also with the minimal set (just
centers), prior to choosing other vertices.

Heights, chords, coordinates, wild denominator and arc coefficients.
Via Emb.Budget and Facet.Rates.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux MarkedSystems PuiseuxBounds
open Arith Real

@[expose] public noncomputable section

variable {A I : Type} [CommRing A] {m : Option (Sheet A)} {B : I → Build A}
  {V : I → Finset A}

abbrev Dye (B : I → Build A) := Rig B → Emb qbar → ℝ

/-- Admissible slope. -/
def Palette (m : Option (Sheet A)) (V : I → Finset A) (f : Dye B) : Prop :=
  ∃ (N : ℕ) (T : Finset A) (H : (A →+* qbar) → ℝ), (∀ b, 0 ≤ H b) ∧
    ∀ a, Emb.Budget (f a) (N * a.load T) ∧
    ((∀ i, a.u i = 0 ∨ a.u i = Polynomial.X) → ∀ v, f a v ≤ H a.b * a.strain v.base) ∧
    ∀ σ M, Box m B V a.b a.u T σ M → f a (Emb.ofCompleted none σ) ≤ N * (1 + M)

lemma Box.shrink {V' : I → Finset A} {T T' : Finset A} {b u σ M}
    (h : Box m B V b u T σ M) (hV : V' ≤ V) (hT : T' ⊆ T) :
    Box m B V' b u T' σ M :=
  have k (i : I) (x) (hx : inside V' i x) : inside V i x := by
    cases x
    · trivial
    · exact hV i hx
  { h with
    bound i x hx := h.bound i x (k i x hx)
    chord i x hx := h.chord i x (k i x hx)
    test hm x hx := h.test hm x (hT hx) }

lemma Rig.load_mono (a : Rig B) {T T' : Finset A} (h : T ⊆ T') :
    a.load T ≤ a.load T' := by
  unfold load
  exact add_le_add (add_le_add (add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => height_nonneg _))) le_rfl) le_rfl

lemma Rig.strain_one (a : Rig B) (p) : 1 ≤ a.strain p :=
  le_add_of_nonneg_right posLog_nonneg

lemma Rig.load_one [Finite I] (a : Rig B) (T) : 1 ≤ a.load T := by
  refine le_trans ?_ (a.load_mono (Finset.empty_subset T))
  rw [load, Finset.sum_empty, add_zero]
  linarith [log_natCast_nonneg a.e.val, arcCost_nonneg a.u]

namespace Palette
variable {f g : Dye B}

lemma nonneg (h : Palette m V f) (a : Rig B) (v) : 0 ≤ f a v := by
  obtain ⟨_, _, _, -, h⟩ := h
  exact (h a).1.nonneg v

lemma light (h : Palette m V f) (a : Rig B) : Emb.light (f a) := by
  obtain ⟨_, _, _, -, h⟩ := h
  exact (h a).1.light

lemma expand (h : Palette m V f) {V' : I → Finset A} (hV : V ≤ V') :
    Palette m V' f := by
  obtain ⟨N, T, H, hH, h⟩ := h
  exact ⟨N, T, H, hH, fun a => ⟨(h a).1, (h a).2.1,
    fun σ M b => (h a).2.2 σ M (b.shrink hV le_rfl)⟩⟩

lemma zero : Palette m V (fun (_ : Rig B) _ => 0) := by
  refine ⟨0, ∅, fun _ => 0, fun _ => le_rfl, fun a => ?_⟩
  simpa using (Emb.Budget.zero (K := qbar))

lemma add (h : Palette m V f) (k : Palette m V g) :
    Palette m V (fun a v => f a v + g a v) := by
  classical
  obtain ⟨N, T, H, hH, h⟩ := h
  obtain ⟨N', T', H', hH', k⟩ := k
  refine ⟨N + N', T ∪ T', fun b => H b + H' b, fun b => add_nonneg (hH b) (hH' b), fun a => ?_⟩
  rw [Nat.cast_add]
  have t : T ⊆ T ∪ T' := Finset.subset_union_left
  have t' : T' ⊆ T ∪ T' := Finset.subset_union_right
  simp only [add_mul]
  refine ⟨((h a).1.add (k a).1).mono ?_,
    fun e v => add_le_add ((h a).2.1 e v) ((k a).2.1 e v),
    fun σ M b => add_le_add ((h a).2.2 _ _ (b.shrink le_rfl t)) ((k a).2.2 _ _ (b.shrink le_rfl t'))⟩
  gcongr
  · exact a.load_mono t
  · exact a.load_mono t'

lemma scale (h : Palette m V f) (n : ℕ) :
    Palette m V (fun a v => n * f a v) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul]; exact zero
  | succ n ih => simpa [Nat.cast_succ, add_mul] using ih.add h

lemma sum {ι : Type*} {s : Finset ι} {u : ι → Dye B} (h : ∀ i ∈ s, Palette m V (u i)) :
    Palette m V (fun a v => ∑ i ∈ s, u i a v) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Palette

lemma fee_le (v : Emb qbar) (x : qbar) (r : ℝ) :
    fee v x ≤ r ↔ 0 ≤ r ∧ v.abv x ≤ exp r := by
  rw [fee, log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left ..)), max_le_iff,
    one_le_exp_iff]

lemma fee_nonneg (v : Emb qbar) (x : qbar) : 0 ≤ fee v x :=
  ((fee_le ..).mp le_rfl).1

lemma fee_ok (v : Emb qbar) (x : qbar) : v.abv x ≤ exp (fee v x) :=
  ((fee_le ..).mp le_rfl).2

lemma budget_fee (x : qbar) : Emb.Budget (fun v => fee v x) (height x) :=
  have h := Set.finite_range_const (α := Unit) (c := x)
  (Emb.budget_logsAff h).of_le (fun _ => fee_nonneg ..) fun v =>
    (fee_le ..).mpr ⟨v.logsAff_nonneg h, v.abv_le_exp_logsAff h ()⟩

def serve (m : Option (Sheet A)) (v : Emb qbar) (x : qbar) : ℝ :=
  if m.isNone && v.base.isNone then 0 else fee v x

lemma serve_nonneg (m : Option (Sheet A)) (v : Emb qbar) (x : qbar) : 0 ≤ serve m v x := by
  unfold serve; split
  · exact le_rfl
  · exact fee_nonneg ..

lemma abv_inf (σ : qbar →+* ℂ) (x) :
    (Emb.ofCompleted none σ).abv x = ‖σ x‖ := by
  rw [← Emb.norm_cHom, Emb.cHom_ofCompleted]

lemma budget_base (f : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ f p)
    {r : ℝ} (h : HasSum f r) :
    Emb.Budget (fun v : Emb qbar => f v.base) r := by
  have l := Emb.light.comp_base (K := qbar) h.summable
  exact ⟨l, fun _ => nn _, (l.hasSum.unique (by simpa only [Emb.contribution_apply,
    Emb.localMean_const] using h)).le⟩

lemma fine_exists : ∃ d : Option Nat.Primes → ℝ, (∀ p, 0 < d p) ∧ Summable d ∧
    Emb.Budget (fun v : Emb qbar => d v.base) 1 ∧ ∀ p, d p ≤ 1 := by
  obtain ⟨d, hd, c, h, lt⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero (Option Nat.Primes)
  have k := NNReal.hasSum_coe.mpr h
  have le : (c : ℝ) ≤ 1 := by exact_mod_cast lt.le
  exact ⟨_, fun p => NNReal.coe_pos.mpr (hd p), k.summable,
    (budget_base _ (fun _ => NNReal.coe_nonneg _) k).mono le,
    fun p => (k.summable.le_tsum p (fun _ _ => NNReal.coe_nonneg _)).trans
      (k.tsum_eq.trans_le le)⟩

lemma wild_dvd {n e : ℕ} (he : e ≠ 0) (d : n ∣ e) (v : Option Nat.Primes) :
    wild v n ≤ wild v e := by
  obtain ⟨m, rfl⟩ := d
  by_cases h : v = none
  · simp [h]
  let := completedAt.isUltrametricDist h
  rw [wild, wild, ite_eq_right h, ite_eq_right h, neg_le_neg_iff]
  refine log_le_log (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr he)) ?_
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)

lemma fee_nat (v : Emb qbar) (n : ℕ) :
    fee v ((n : qbar)⁻¹) ≤ wild v.base n := by
  rw [fee, ← posLog_eq_log_max_one (v.abv.nonneg _),
    ← Emb.norm_cHom, map_inv₀, map_natCast, norm_inv, posLog_apply, log_inv]
  have : -log ‖(n : completedAt v.base)‖ ≤ wild v.base n := by
    generalize v.base = p
    by_cases h : p = none
    · subst p
      rw [wild_none]
      change -log ‖(n : ℂ)‖ ≤ 1
      rw [Complex.norm_natCast]
      linarith [log_natCast_nonneg n]
    · rw [wild, ite_eq_right h]
  exact max_le (wild_nonneg ..) this

variable [Finite I]

lemma palette_arc : Palette m V (fun a : Rig B => arcSlope a.u) := by
  refine ⟨1, ∅, fun _ => 0, fun _ => le_rfl, fun a => ?_⟩
  simp only [Nat.cast_one, one_mul, zero_mul]
  refine ⟨⟨light_arcSlope _, arcSlope_nonneg _, ?_⟩,
    fun h v => (arcSlope_trivial _ h v).le, fun σ M b => ?_⟩
  · rw [Rig.load, arcCost, Finset.sum_empty]
    linarith [log_natCast_nonneg a.e.val]
  · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [arcSlope_le_iff _ _ b.nonneg]
    intro i n _
    rw [abv_inf]
    exact b.arc i n

lemma palette_wild : Palette m V (fun (a : Rig B) v => wild v.base a.e.val) := by
  refine ⟨1, ∅, fun _ => 1, fun _ => zero_le_one, fun a => ?_⟩
  simp only [Nat.cast_one, one_mul]
  refine ⟨(budget_base _ (fun _ => wild_nonneg ..) (LocalEstimates.Facet.hasSum_wild _)).mono ?_,
    fun _ v => ?_, fun σ M b => ?_⟩
  · rw [Rig.load, Finset.sum_empty, add_zero]
    exact le_add_of_nonneg_right (arcCost_nonneg _)
  · by_cases h : v.base = none
    · rw [h, wild_none]; exact a.strain_one _
    rw [Rig.strain, norm_inv, posLog_apply, log_inv, wild, ite_eq_right h]
    exact le_add_of_nonneg_of_le zero_le_one (le_max_right ..)
  · exact le_add_of_nonneg_right b.nonneg

lemma palette_unit (f : Emb qbar → ℝ) (b : Emb.Budget f 1) (le : ∀ v, f v ≤ 1) :
    Palette m V (fun _ : Rig B => f) := by
  refine ⟨1, ∅, fun _ => 1, fun _ => zero_le_one, fun a => ?_⟩
  simp only [Nat.cast_one, one_mul]
  exact ⟨b.mono (a.load_one _), fun _ v => (le v).trans (a.strain_one _),
    fun _ _ box => (le _).trans (le_add_of_nonneg_right box.nonneg)⟩

lemma palette_heat : Palette m V (fun (_ : Rig B) v => v.arch 1) :=
  palette_unit _ (.arch zero_le_one) (fun v => by unfold Emb.arch; split <;> simp)

lemma palette_coordinate (x : A) (f : (A →+* qbar) → Emb qbar → ℝ)
    (h : ∀ b, Emb.Budget (f b) (height (b x)))
    (ok : ∀ b u σ M, Box m B V b u {x} σ M → f b (Emb.ofCompleted none σ) ≤ M) :
    Palette m V (fun a : Rig B => f a.b) := by
  choose C bound using fun b => (h b).light.bounded
  refine ⟨1, {x}, fun b => |C b|, fun _ => abs_nonneg _, fun a => ?_⟩
  simp only [Nat.cast_one, one_mul]
  refine ⟨(h _).mono ?_, fun _ v => ?_,
    fun _ _ box => (ok _ _ _ _ box).trans (le_add_of_nonneg_left zero_le_one)⟩
  · rw [Rig.load, Finset.sum_singleton]
    linarith [log_natCast_nonneg a.e.val, arcCost_nonneg a.u]
  · exact ((le_abs_self _).trans ((bound _ v).trans (le_abs_self _))).trans
      (le_mul_of_one_le_right (abs_nonneg _) (a.strain_one _))

lemma palette_at {i x} (hx : inside V i x) :
    Palette m V (fun (a : Rig B) v => fee v (a.b ((B i).atPt x))) := by
  refine palette_coordinate _ (fun b v => fee v (b ((B i).atPt x))) (fun _ => budget_fee _)
    (fun b u σ M box => ?_)
  rw [fee_le, abv_inf]
  exact ⟨box.nonneg, box.bound i x hx⟩

lemma palette_chord {i x} (hx : inside V i x) :
    Palette m V (fun (a : Rig B) v => chord (B i).C ((B i).atPt x) a.b v) := by
  let c := (B i).atPt x
  refine Palette.sum (u := fun d a v => fee v ((a.b c - a.b d)⁻¹)) ?_
  intro d hd
  refine palette_coordinate (c - d) (fun b v => fee v ((b c - b d)⁻¹))
    (fun b => ?_) (fun b u σ M box => ?_)
  · rw [map_sub, ← height_inv]
    exact budget_fee _
  · rw [fee_le, abv_inf, map_inv₀, norm_inv, map_sub]
    refine ⟨box.nonneg, ?_⟩
    by_cases h : c = d
    · simp [h, (exp_pos M).le]
    have k := box.chord i x hx d hd h
    simpa [exp_neg] using one_div_le_one_div_of_le (exp_pos _) k

/-- Archimedean stationary discount. -/
def desk (m : Option (Sheet A)) (T : Finset A) (b : A →+* qbar) (v : Emb qbar) :=
  if m.isNone && v.base.isNone then v.arch 1 else start T b v

lemma palette_desk (T : Finset A) :
    Palette m V (fun (a : Rig B) v => desk m T a.b v) := by
  have eq b v : desk m T b v = v.arch 1 + ∑ x ∈ T, serve m v (b x) := by
    unfold desk
    split
    · rename_i h
      simp only [serve, h, ↓reduceIte, Finset.sum_const_zero, add_zero]
    · rename_i h
      simp only [start, serve, ite_eq_right h]
  simp_rw [eq]
  refine palette_heat.add (Palette.sum (u := fun x a v => serve m v (a.b x)) ?_)
  intro x _
  refine palette_coordinate x (fun b v => serve m v (b x))
    (fun b => (budget_fee _).of_le (fun _ => serve_nonneg ..) (fun v => ?_))
    (fun b u σ M box => ?_)
  · unfold serve
    split
    · exact fee_nonneg ..
    · exact le_rfl
  · unfold serve
    split
    · exact box.nonneg
    rename_i h
    rw [fee_le, abv_inf]
    refine ⟨box.nonneg, box.test (fun hm => h ?_) x (Finset.mem_singleton_self _)⟩
    rw [hm]
    rfl

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
