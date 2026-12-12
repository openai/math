/-
Modified from Schanuel.Compression.Packing, Schanuel.Compression.BlockCode;
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Compression.Block
import OAI.NumberTheory.Transcendence.Entropic.P.Copies

/-!
# Weakly good cuts can be aligned through a third cut

As in the PeriodRelations project. Here we use a weaker notion of approximation,
so that e.g. any balanced partition sequence of optimal rate permitting
determination with high probability (as in the D2 proof) is covered.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Compression

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation Filter Topology
open scoped Alphabet

variable [Digit] {ι X A B : Type} [Alphabet X]

namespace Cut

variable (P Q : Cut X)

lemma loss_joint {f : X → A} {g : X → B} (h : Refines f g) :
    loss (P.key ⊔ᵣ Q.key) (max (width P.K) (width Q.K)) ≤
      (unif X).CE f P.key + (unif X).CE g Q.key + (width Q.K - shannon g) := by
  let r := max (width P.K) (width Q.K)
  let μ := unif X
  let S := P.key ⊔ᵣ Q.key
  have L : loss S r = shannon S - r := by
    rw [← avg_info]
    calc
      _ = μ.avg (fun x => info S x - r) := μ.avg_congr fun x _ =>
        abs_of_nonneg <| sub_nonneg.mpr <| max_le
          (by rw [← P.info_key x]; exact info_mono .fst x)
          (by rw [← Q.info_key x]; exact info_mono .snd x)
      _ = _ := by rw [Law.avg_sub, Law.avg_const]
  rw [L]
  have a := μ.CE_triangle Q.key g P.key
  have b : μ.CE g P.key ≤ (unif X).CE f P.key :=
    Law.CE_mono h.reads
  have d := μ.H_pair_comm g Q.key
  rw [μ.H_pair, μ.H_pair] at d
  unfold shannon
  rw [Law.H_pair_comm, Law.H_pair]
  have p : μ.H P.key ≤ r := P.key_shannon.le.trans (le_max_left ..)
  have q : μ.H Q.key = width Q.K := Q.key_shannon
  linarith only [a,b,d,p,q]

lemma ceil_le (f : X → A) (d : P.K → A) :
    (unif X).CE f P.key ≤ width X * (unif X).prob (fun x => d (P.key x) ≠ f x) + 1 := by
  classical
  rw [Law.prob_not _ (fun x => d (P.key x) = f x), mul_sub, mul_one]
  let := Fintype.ofFinite X
  apply Law.CE_le_freq (t := Finset.univ.image f)
  · rw [width, Real.exp_log (by exact_mod_cast Alphabet.card_pos X), Nat.card_eq_fintype_card]
    exact_mod_cast Finset.card_image_le.trans (Finset.card_univ (α := X)).le
  · intro x _
    simp
  · intro x _
    exact ⟨{d (P.key x)}, by simp, fun y _ h e => by rw [← h]; simpa using e.symm⟩

end Cut

variable {S : Scale ι} {P Q : Cuts S X} {f : X → A} {g : X → B}

/-- The partition represents a statistic. Rate equality, and
missing information sublinear. -/
structure Recipe (P : Cuts S X) (f : X → A) : Prop where
  rate : Rate P (shannon f)
  ceil : Tendsto (fun i =>
      (unif (Word X (S.length i))).CE (words f (S.length i)) (P i).key / S.length i)
    S.base (𝓝 0)

/-- Statistic word recoverable from key with high probability. -/
def Recovers (P : Cuts S X) (f : X → A) : Prop :=
  ∃ d : ∀ i, (P i).K → Word A (S.length i), Tendsto (fun i =>
    (unif (Word X (S.length i))).prob (fun x => d i ((P i).key x) ≠ words f (S.length i) x)) S.base (𝓝 0)

lemma Recovers.recipe (h : Recovers P f) (hr : Rate P (shannon f)) : Recipe P f := by
  refine ⟨hr, ?_⟩
  obtain ⟨d, hd⟩ := h
  have k := ((S.slope (width X)).mul hd).add ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp S.large)
  rw [mul_zero, add_zero] at k
  refine squeeze_zero (fun _ => div_nonneg (Law.CE_nonneg _ _ _) (Nat.cast_nonneg _)) (fun i => ?_) k
  rw [← width_word, div_mul_eq_mul_div, Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right ((P i).ceil_le _ _) (Nat.cast_nonneg _)

lemma Code.recovers (h : Code P f) : Recovers P f := by
  refine ⟨fun i k => words f _ ((P i).join k Classical.ofNonempty), ?_⟩
  refine squeeze_zero (fun _ => Law.prob_nonneg _ _) (fun i => Law.prob_mono _ ?_) h.error
  intro x _ bad pure
  exact bad (((P i).pure_iff _ _).mp pure _ ((P i).key_join _ _))

lemma Code.recipe (h : Code P f) : Recipe P f := h.recovers.recipe h.rate

lemma compatible (p : Recipe P f) (q : Recipe Q g) (h : Refines f g) :
    ∃ D, Rate D (shannon f) ∧ Nested D P ∧ Nested D Q := by
  let z := fun i => (P i).key ⊔ᵣ (Q i).key
  let r := fun i => max (width (P i).K) (width (Q i).K)
  have hl : Tendsto (fun i => loss (z i) (r i) / S.length i) S.base (𝓝 0) := by
    have l := (p.ceil.add q.ceil).add
      (Filter.Tendsto.sub q.rate (S.slope (shannon g)))
    rw [add_zero, sub_self, add_zero] at l
    refine squeeze_zero (fun i => div_nonneg (loss_nonneg _ _) (Nat.cast_nonneg (S.length i))) ?_ l

    intro i
    rw [← shannon_words, ← sub_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right ((P i).loss_joint (Q i) (words_mono h (S.length i)))
      (Nat.cast_nonneg (S.length i))
  have hs := Tendsto.max p.rate q.rate
  simp_rw [max_div_div_right (Nat.cast_nonneg _), max_eq_left (shannon_mono h)] at hs
  obtain ⟨D,rate,err,size⟩ := compress_words z r (shannon f)
    (fun i => le_max_of_le_left (width_nonneg _))
    (fun i => max_le (P i).width_key_le (Q i).width_key_le)
    hl hs
  refine ⟨D,rate,?_,?_⟩
  · refine nested_of_error ?_ (fun i => le_trans (le_max_left ..) (size i))
    exact squeeze_zero (fun _ => Cut.error_nonneg _ _) (fun i => (D i).error_mono .fst) err
  · refine nested_of_error ?_ (fun i => le_trans (le_max_right ..) (size i))
    exact squeeze_zero (fun _ => Cut.error_nonneg _ _) (fun i => (D i).error_mono .snd) err

end OAI.NumberTheory.Transcendence.PeriodBounds.Compression
