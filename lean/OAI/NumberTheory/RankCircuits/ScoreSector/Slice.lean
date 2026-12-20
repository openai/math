module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Basic
public import OAI.NumberTheory.RankCircuits.ScoreSector.Rectangle
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

/-! ## Slicing by histograms -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

open Filter

namespace OAI.NumberTheory.RankCircuits.ScoreSector

namespace Trial

/-- Strings of strings. -/
def comp (t : Trial L) (r : Trial t.M) : Trial L where
  I := r.I × t.I
  A := r.A
  M := r.M
  word a i := t.word (r.word a i.1) i.2
  loc i := (t.loc i.2).comp (r.loc i.1)

lemma len_comp (t : Trial L) (r : Trial t.M) :
    (t.comp r).len = r.len * t.len := Fintype.card_prod _ _

lemma score_comp (t : Trial L) (r : Trial t.M) (w : X → ℝ) :
    (t.comp r).score w = r.score (t.score w) :=
  funext fun _ => Fintype.sum_prod_type _

lemma read_comp [CommMonoid K] (t : Trial L) (r : Trial t.M) (T : X → K) :
    (t.comp r).read T = r.read (t.read T) :=
  funext fun _ => Fintype.prod_prod_type _

lemma hist_comp (t : Trial L) {r : Trial t.M} (hr : r.Hist) :
    (t.comp r).Hist := fun a b s => by
  obtain ⟨e, he⟩ := hr a b s
  exact ⟨e.prodCongr (.refl _), fun i => t.loc i.2 _ (he i.1)⟩

end Trial

lemma eventually_log_types (I : Type) [Finite I] {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * Real.log (Nat.card (I → Fin (n + 1))) ≤ n * ε := by
  rcases hc.eq_or_lt with rfl | hc
  · exact Eventually.of_forall fun n => by rw [zero_mul]; positivity
  filter_upwards [eventually_bits_types I (show 0 < ε / c / Real.log 2 by positivity)] with n hn
  rw [bits, Real.logb, mul_comm _ (n : ℝ), ← mul_div_assoc, div_le_div_iff_of_pos_right
    (show 0 < Real.log 2 by positivity), ← mul_div_assoc, le_div_iff₀ hc] at hn
  rwa [mul_comm]

namespace Slice
variable {n : ℕ}

abbrev Bins (L : Layout S X) := (s : L.supp) × L.Leg s

def counts (L : Layout S X) (x : Fin n → X) (b : Bins L) : Fin (n+1) :=
  wordType (fun i => L.coord b.1 (x i)) b.2

lemma sameHist_of_counts {x y : Fin n → X} (h : counts L x = counts L y) :
    L.SameHist x y := fun s => by
  by_cases hs : s ∈ L.supp
  · have he : wordType (fun i => L.coord s (x i)) = wordType (fun i => L.coord s (y i)) :=
      funext fun j => congrFun h ⟨⟨s,hs⟩, j⟩
    obtain ⟨σ, hσ⟩ := perm_of_wordType_eq he
    exact ⟨σ, fun i => (L.coord_eq_iff ..).mp (hσ i).symm⟩
  · exact ⟨.refl _, fun _ => L.rel_of_notMem hs _ _⟩

def countsFiber (b : Bins L → Fin (n+1)) : Set (Fin n → X) := {x | counts L x = b}

lemma rectangle_part (b : Bins L → Fin (n+1)) : (L.pow n).Rectangle (countsFiber b) :=
  fun _ x hx => funext fun ⟨s,j⟩ => by
    obtain ⟨y, hy, h⟩ := hx s
    have e : (fun i => L.coord s (x i)) = fun i => L.coord s (y i) :=
      funext fun i => L.at_coord s _ _ (h i)
    calc
      _ = counts L y ⟨s,j⟩ := congrFun (congrArg wordType e) j
      _ = _ := congrFun (show counts L y = b from hy) _

variable [Finite X]

def trial [NeZero n] (b : Bins L → Fin (n+1)) : Trial L where
  I := Fin n
  A := countsFiber b
  M := (rectangle_part b).layout
  word := Subtype.val
  loc i _ _ _ h := h i

lemma hist_trial [NeZero n] (b : Bins L → Fin (n+1)) : (trial b).Hist :=
  fun x y => sameHist_of_counts (Eq.trans x.property (Eq.symm y.property))

end Slice
end OAI.NumberTheory.RankCircuits.ScoreSector

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Slice in
/-- A nonzero ordinary price can be approximated by histogram trials. -/
lemma exists_hist_trial [Finite X] (L : Layout S X) (hT : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Trial L, t.Hist ∧ t.read T ≠ 0 ∧
      (t.len : ℝ) * (P.real L T - ε) ≤ P.real t.M (t.read T) := by
  rcases isEmpty_or_nonempty S with h | ⟨⟨s⟩⟩
  · refine ⟨single L, fun _ _ s => isEmptyElim s, by rwa [read_single], ?_⟩
    rw [len_single, read_single, Nat.cast_one, one_mul]
    exact sub_le_self _ hε.le
  have : Finite ↥L.supp := L.finite_supp
  let s' := insert s L.finite_supp.toFinset
  have hs : s'.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s' := by simp [s']
  obtain ⟨n, hn, hnε⟩ := ((eventually_gt_atTop 0).and
    (eventually_log_types (Bins L) (P.width_nonneg _ hs) hε)).exists
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite (Bins L)
  let D (b : Bins L → Fin (n+1)) := (countsFiber b).indicator (tpow T n)
  have hd : ∑ b, D b = tpow T n := by
    funext x
    simp only [Finset.sum_apply, D, Set.indicator, countsFiber, Set.mem_ofPred_eq]
    classical
    rw [Finset.sum_eq_single (counts L x)]
    · exact ite_eq_left rfl
    · intro b _ hb
      exact ite_eq_right (Ne.symm hb)
    · exact fun h => (h (Finset.mem_univ _)).elim

  obtain ⟨b, hb, hp⟩ := P.exists_term_real hs ((L.supp_pow n).trans hL)
    (T := D) (hd ▸ tpow_ne_zero hT n)
  refine ⟨trial b, hist_trial b, ?_, ?_⟩
  · apply (P.val_eq_bot (L := (rectangle_part b).layout)).not.mp
    rw [show (trial b).read T = fun x : countsFiber b => tpow T n x from rfl, P.val_rectangle]
    exact P.val_eq_bot.not.mpr hb
  · have hpow : P.real (L.pow n) (tpow T n) = n * P.real L T := by
      simpa using P.real_tpi (fun _ : Fin n => L) (fun _ => hT)
    rw [show (trial b).len = n from Fintype.card_fin n]
    change _ ≤ P.real (rectangle_part b).layout (fun x => tpow T n x)
    rw [P.real_rectangle, mul_sub, sub_le_iff_le_add]
    rw [hd, hpow, ← Nat.card_eq_fintype_card] at hp
    exact hp.trans (add_le_add le_rfl hnε)

/-- To bound sector price it's enough to bound trials with fixed histograms. -/
lemma sector_le_of_hist_flat {z : EReal}
    (h : ∀ t : Trial L, t.Hist → t.Flat w → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ z) :
    P.sector L w T ≤ z := by
  refine P.sector_le fun t ht a ha => ?_
  by_contra! hlt
  obtain ⟨y, hy, hyy⟩ := EReal.exists_between_coe_real hlt
  rw [EReal.coe_lt_coe_iff, payoff, lt_div_iff₀ t.cast_len_pos] at hyy
  obtain ⟨r, hr, hne, hp⟩ := P.exists_hist_trial t.M
    (show t.read T ≠ 0 from fun e => ha (congrFun e _)) (sub_pos.mpr hyy)
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
  have hscore (x) : (t.comp r).score w x = r.len * t.score w a := by
    conv_lhs => rw [score_comp, show t.score w = fun _ => t.score w a from funext fun j => ht j a]
    exact score_const ..
  have hz := h _ (t.hist_comp hr) (fun _ _ => by rw [hscore, hscore]) b
    (by rw [read_comp]; exact hb)
  simp only [payoff, read_comp] at hz
  have hi := EReal.coe_lt_coe_iff.mp (hz.trans_lt hy)
  rw [div_lt_iff₀ (t.comp r).cast_len_pos, len_comp, Nat.cast_mul] at hi
  change P.real r.M _ + _ < _ at hi
  rw [hscore b] at hi
  linarith only [hp, hi]

lemma sector_le_of_hist {z : EReal}
    (h : ∀ t : Trial L, t.Hist → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ z) :
    P.sector L w T ≤ z :=
  P.sector_le_of_hist_flat fun t ht _ => h t ht

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
